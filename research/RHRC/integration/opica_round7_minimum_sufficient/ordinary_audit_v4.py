"""Independently replay ordinary MSM lane evidence in its exact graph context."""
from pathlib import Path
import shutil
import tempfile
from .execution_context_v4 import lane_targets,verify_context,CONDITIONAL
from .evidence_v2 import verify_lane_provider
from .dispositions_v2 import complete_search
from ..opica_round7_unified_compression.common import load,require,digest
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.transport import verify

LANES=("support","supplier","historical","calibration","composition")

def reconcile_ordinary(base_graph,folders,proof,*,include_composition=True):
    """No later or unrelated lane's providers are visible to an earlier search."""
    lanes=LANES if include_composition else LANES[:-1]
    require(set(folders)==set(lanes),"ordinary lane artifact denominator differs")
    rows={};proofs=[];origin={}
    with tempfile.TemporaryDirectory(prefix="msm-lane-audit-") as tmp:
        for which in lanes:
            root,report=folders[which];verify(root)
            require(load(root/"MSM_LANE.json")==report and report["lane"]==which,"lane wrapper differs")
            wanted=lane_targets(which)
            require([r["id"] for r in report["records"]]==[t["id"] for t in wanted],"lane target denominator/order differs")
            path=Path(tmp)/"working.sqlite";shutil.copyfile(base_graph,path)
            graph=Graph(path,existing=True);providers=[]
            try:
                if which=="composition":
                    # Match the producer's dependency-order reconstruction of
                    # support/supplier providers, including its fresh named replays.
                    pending={k:v for k,v in origin.items() if v[2] in {"support","supplier"}}
                    while pending:
                        available={p["target"] for p in providers};decls={p["declaration"] for p in providers}
                        ready=[k for k,(folder,row,lane) in pending.items()
                               if set(row["target"].get("prerequisites",[]))<=available
                               and set(row["provider"]["parents"])<=decls]
                        require(ready,"composition parent cycle or missing source")
                        for k in sorted(ready,key=lambda k:(pending[k][1]["provider"]["generation"],k)):
                            folder,row,_=pending.pop(k)
                            restored=root/"imported-providers"/k
                            providers.append(verify_lane_provider(folder,row,graph,providers,provider_work=restored))
                for target,row in zip(wanted,report["records"]):
                    k=target["id"];require(k not in rows and row["target"]==target,"ordinary target policy differs")
                    folder=root/"targets"/k
                    if folder.is_dir():
                        verify_context(row,target,providers)
                        p=proof(folder,row,graph,providers=providers)
                        if p:proofs.append(p)
                        if row.get("provider"):
                            require(which in {"support","supplier","historical"},"unauthorized lane provider")
                            providers.append(verify_lane_provider(folder,row,graph,providers))
                            origin[k]=(folder,row,which)
                    else:
                        require(row["status"]=="BLOCKED_PRIOR_MATERIALIZATION" and not row.get("provider")
                                and not complete_search(row),"missing ordinary target evidence")
                    rows[k]=row
                require(report["providers"]==[p for p in providers if p["target"] in {t["id"] for t in wanted}],
                        "lane provider output population differs")
            finally:
                graph.db.close();path.unlink(missing_ok=True)
    return rows,proofs,origin
