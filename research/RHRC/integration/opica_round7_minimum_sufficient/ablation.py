"""Execute frozen arithmetic budgets in independently accounted runner groups."""
from __future__ import annotations
import argparse
from contextlib import nullcontext
from pathlib import Path
import shutil
import subprocess
import time
from .policy import OPEN,read,target_by_id
from .compiler import check_graph,epoch as stage_epoch,overlay,source_files,run
from .freeze import arithmetic_members
from .orchestrator import execute_target
from .historical_projection import restrict
from ..opica_round7_unified_compression.common import require,write,digest,load,safe_output,canonical
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.provenance import first_donor_edges
from ..opica_round7_unified_compression.transport import seal
from ..opica_round7_unified_compression.resource_guard import remaining

def reference(graph,out):
    p=read("ABLATION_POLICY.json");root=p["reference_root"]
    members=graph.closure(root);require(graph.check_closed(members),"BLOCKED_BASELINE")
    a=arithmetic_members(graph,members);require(a,"empty D3 attributed reference")
    edges=first_donor_edges(graph,root)
    pressure=sorted({x["to"] for x in edges})
    baseline=graph.target_statement(root,"type")
    require(baseline and baseline.get("type_sha256"),"D3 reference type absent")
    r={"root":root,"count":len(a),"sha256":digest(sorted(a)),"closure_count":len(members),
       "reference_type_sha256":baseline["type_sha256"],
       "closure_sha256":digest(sorted(members)),"pressure":pressure,"first_attributed_edges":edges,
       "scope":"CURRENT_COMBINED_D3_REFERENCE","claims":OPEN}
    write(out/"REFERENCE.json",r)
    with (out/"reference-arithmetic.jsonl").open("xb") as f:
        for n in sorted(a):f.write(canonical({"name":n}))
    return {**r,"members":a}

def cell_target(cell):
    p=read("ABLATION_POLICY.json")
    l=next(x for x in p["lanes"] if x["id"]==cell["lane"])
    orig=target_by_id("s1-independent-supplier" if cell["lane"]=="S1_SUPPLIER" else "s1-composed-rh")
    return {**orig,"id":cell["id"],"objective":"arithmetic-ablation","prerequisites":[],
            "terminal_candidate":cell["lane"]!="S1_SUPPLIER","calibration":cell["calibration"],
            "exclude_suppliers":l["exclude"],"required_denials":l["exclude"]}

def execute(stage,result,shared,out,group):
    require(type(group)is int and 0<=group<30,"ablation group outside reviewed matrix")
    e=check_graph(shared);actual=stage_epoch(stage,result,"research")
    for k in ("head","tree","compiler","package_lock_sha256","effective_source_digest","run","attempt","definition_sha256"):
        require(e[k]==actual[k],"ablation stage differs: "+k)
    out=safe_output(out);deadline=time.monotonic()+remaining(17400)
    p=read("ABLATION_POLICY.json");cells=p["cells"][group*4:group*4+4]
    require(len(cells)==4 and len({c["scope"] for c in cells})==1,"ablation partition changed")
    path=out/"working.sqlite";shutil.copyfile(shared/"graph.sqlite",path);graph=Graph(path,existing=True)
    records=[];ref=None
    try:
        ref=reference(graph,out)
        with overlay(stage,"research",result) as ov:
            scope=cells[0]["scope"]
            context=restrict(stage,out/"projection",scope) if scope!="CURRENT_COMBINED" else nullcontext((None,None))
            with context as (allowed,projection):
                ex={**e,"ablation_scope":scope}
                if projection:ex["projection_source_digest"]=projection["effective_source_digest"]
                for c in cells:
                    t=cell_target(c)
                    row=execute_target(stage,graph,ex,t,[],out/c["id"],deadline,cell=c,reference=ref,
                                       restricted_modules=allowed)
                    target=graph.target_statement(t["root"],t["kind"])
                    same_type=bool(target and target["type_sha256"]==ref["reference_type_sha256"])
                    comparison=("PROJECTED_D3_BUDGET_ONLY" if projection else
                                "EXACT_CURRENT_REFERENCE" if same_type else "CURRENT_D3_BUDGET_ONLY")
                    records.append({"cell":c,"result":row,"comparison":comparison,
                                    "target_type_sha256":target["type_sha256"] if target else None,
                                    "reference_type_sha256":ref["reference_type_sha256"],
                                    "projection_source_digest":ex.get("projection_source_digest"),
                                    "reference_sha256":ref["sha256"],
                                    "same_type":same_type,"cross_epoch_compression":False})
    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:
        write(out/"ABORTED.json",{"reason":str(exc)[:1500],"claims":OPEN})
    finally:graph.db.close();path.unlink(missing_ok=True)
    seen={x["cell"]["id"] for x in records}
    for c in cells:
        if c["id"] not in seen:records.append({"cell":c,"result":{"id":c["id"],"status":"BLOCKED_PROJECTION_OR_REFERENCE","claims":OPEN}})
    write(out/"MSM_ABLATION_PARTITION.json",{"schema":"OPICA_MSM_ABLATION_PARTITION_V1","epoch":e,"group":group,
           "records":records,"reference_sha256":ref["sha256"] if ref else None,"claims":OPEN})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","result","shared","out"):a.add_argument(n,type=Path)
    a.add_argument("group",type=int);x=a.parse_args();execute(x.stage,x.result,x.shared,x.out,x.group)
