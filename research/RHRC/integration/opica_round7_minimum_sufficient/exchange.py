"""Bounded provider exchange; original V10 denominators remain immutable."""
from __future__ import annotations
import argparse, shutil, time, subprocess
from pathlib import Path
from .policy import OPEN,read,targets
from .compiler import check_graph,epoch as stage_epoch,overlay,source_files,run
from .orchestrator import execute_target,load_providers
from ..opica_round7_unified_compression.common import HERE as BASE,load,require,digest,write,safe_output
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.transport import verify,seal
from ..opica_round7_unified_compression.provider_registry import candidates
from ..opica_round7_unified_compression.provider_materialize import materialize
from ..opica_round7_unified_compression.generation_controller import prepare_imports
from ..opica_round7_unified_compression.resource_guard import remaining

def exchange(stage,result,shared,base,executions,alternates,archives,out):
    e=check_graph(shared);actual=stage_epoch(stage,result,"research")
    for k in ("head","tree","compiler","package_lock_sha256","effective_source_digest","run","attempt","definition_sha256"):
        require(e[k]==actual[k],"exchange stage differs")
    out=safe_output(out);cfg=read("SEARCH_BUDGETS.json")["general_provider"]
    deadline=time.monotonic()+remaining(cfg["seconds"]);rows=[];imported=[];errors=[]
    working=out/"exchange.sqlite";shutil.copyfile(shared/"graph.sqlite",working)
    graph=Graph(working,existing=True)
    try:
        verify(base);be=load(base/"EPOCH_MANIFEST.json")
        for k in ("head","tree","compiler","effective_source_digest","run","attempt"):require(be[k]==e[k],"exchange base epoch differs")
        recipes,rejections=candidates(base,executions,sorted(p for p in alternates.iterdir() if p.is_dir()))
        errors.extend(rejections)
        with overlay(stage,"research",result) as ov:
            require(run(stage,["lake","build",*sorted(source_files("research"))],out/"definitions.log",15000)==0,"exchange definitions blocked")
            ms=load_providers(stage,graph,ov,sorted(p for p in archives.iterdir() if (p/"MSM_LANE.json").is_file()),out/"msm-providers",deadline,e)
            providers=[r for r in ms if not r["calibration"] and not r["terminal_candidate"]]
            # Fresh named reconstruction, not admission of archived objects.
            for recipe in recipes[:cfg["providers_per_generation"]]:
                work=out/("base-"+recipe["candidate"][:20]);work.mkdir()
                prepare_imports(stage,ov,recipe["frozen"]["target"]["imports"],work/"imports.log",deadline)
                r=materialize(stage,ov,graph,recipe,work/"provider",1,deadline)
                p={**r,"target":"v10-"+r["origin_target"],"calibration":False,"terminal_candidate":False,
                    "receipt_sha256":recipe["qualification_sha256"],"proof_sha256":recipe["proof_expression_sha256"],
                    "membership_sha256":recipe["membership_sha256"],"epoch":e,"authority":"FRESH_V10_RECONSTRUCTION"}
                require(not p["parents"],"first generation provider unexpectedly dependent")
                providers.append(p);imported.append(p)
            base_goals=[]
            for t in load(BASE/"TARGETS.json")["targets"]:
                if t.get("terminal_candidate"):continue
                base_goals.append({**t,"id":"exchange-v10-"+t["id"],"kind":t.get("kind","type"),
                    "prerequisites":[],"exclude_suppliers":list(set(t.get("exclude_suppliers",[]))|{t["exclude_supplier"]}),
                    "required_denials":[],"calibration":False,"terminal_candidate":False})
            msm=[t for t in targets() if not t["calibration"] and not t["terminal_candidate"] and not t["prerequisites"]]
            for generation in range(1,cfg["generations"]+1):
                wave=[]
                # Frozen stable order; later waves have separate denominators.
                goals=(base_goals[(generation-1)*3:generation*3]+msm[(generation-1)*3:generation*3])[:cfg["targets_per_generation"]]
                if not providers:
                    for t in goals:wave.append({"id":t["id"],"status":"BLOCKED_NO_QUALIFIED_PROVIDERS"})
                    rows.append({"generation":generation,"records":wave});continue
                new=[]
                for t in goals:
                    if time.monotonic()>=deadline-300:
                        wave.append({"id":t["id"],"status":"DEFERRED_CONFIGURED_BUDGET"});continue
                    if t["id"].startswith("exchange-v10-"):
                        root=graph.target_statement(t["root"],t["kind"])
                        if root:prepare_imports(stage,ov,[root["module"]],out/("imports-"+t["id"]+".log"),deadline)
                    row=execute_target(stage,graph,e,t,providers,out/(str(generation)+"-"+t["id"]),deadline,
                       materialize_result=len(new)<cfg["providers_per_generation"],overlay_path=ov,
                       generation=max([r["generation"] for r in providers]+[0])+1)
                    wave.append(row)
                    if row.get("provider"):new.append(row["provider"])
                    if row.get("fatal_materialization"):raise ValueError("provider materialization aborted")
                providers.extend(new);rows.append({"generation":generation,"records":wave})
    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:
        errors.append({"reason":str(exc)[:1500]})
    finally:graph.db.close();working.unlink(missing_ok=True)
    write(out/"MSM_PROVIDER_EXCHANGE.json",{"schema":"OPICA_MSM_PROVIDER_EXCHANGE_V1","epoch":e,"waves":rows,
          "v10_imported":imported,"errors":errors,"status":"EVIDENCE_ONLY","claims":OPEN})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","result","shared","base","executions","alternates","archives","out"):a.add_argument(n,type=Path)
    x=a.parse_args();exchange(x.stage,x.result,x.shared,x.base,x.executions,x.alternates,x.archives,x.out)
