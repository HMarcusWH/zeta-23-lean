"""Bounded provider exchange; original V10 denominators remain immutable."""
from __future__ import annotations
import argparse, shutil, time, subprocess
from pathlib import Path
from .policy import OPEN,read,targets
from .compiler import check_graph,epoch as stage_epoch,overlay,source_files,run
from .orchestrator import execute_target,load_providers
from .exchange_audit_v4 import wave_goals,base_recipe_pool,imported_record
from .execution_context_v4 import provider_context,admit_wave
from ..opica_round7_unified_compression.common import HERE as BASE,load,require,digest,write,safe_output
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.transport import verify,seal
from ..opica_round7_unified_compression.provider_registry import candidates,provider_identity
from ..opica_round7_unified_compression.provider_materialize import materialize
from ..opica_round7_unified_compression.generation_controller import prepare_imports
from ..opica_round7_unified_compression.resource_guard import remaining

def exchange(stage,result,shared,base,executions,alternates,archives,out):
    e=check_graph(shared);actual=stage_epoch(stage,result,"research")
    for k in ("head","tree","compiler","package_lock_sha256","effective_source_digest","run","attempt","definition_sha256"):
        require(e[k]==actual[k],"exchange stage differs")
    out=safe_output(out);cfg=read("SEARCH_BUDGETS.json")["general_provider"]
    deadline=time.monotonic()+remaining(cfg["seconds"]);rows=[];imported=[];errors=[];pool=None;recipes=[];initial=[];final=[]
    working=out/"exchange.sqlite";shutil.copyfile(shared/"graph.sqlite",working)
    graph=Graph(working,existing=True)
    try:
        verify(base);be=load(base/"EPOCH_MANIFEST.json")
        for k in ("head","tree","compiler","effective_source_digest","run","attempt"):require(be[k]==e[k],"exchange base epoch differs")
        recipes,pool=base_recipe_pool(base,executions,alternates)
        with overlay(stage,"research",result) as ov:
            require(run(stage,["lake","build",*sorted(source_files("research"))],out/"definitions.log",15000)==0,"exchange definitions blocked")
            ms=load_providers(stage,graph,ov,sorted(p for p in archives.iterdir() if (p/"MSM_LANE.json").is_file()),out/"msm-providers",deadline,e)
            providers=[r for r in ms if not r["calibration"] and not r["terminal_candidate"]]
            # Fresh named reconstruction, not admission of archived objects.
            for recipe in recipes[:cfg["providers_per_generation"]]:
                work=out/("base-"+provider_identity(recipe));work.mkdir()
                prepare_imports(stage,ov,recipe["frozen"]["target"]["imports"],work/"imports.log",deadline)
                r=materialize(stage,ov,graph,recipe,work/"provider",1,deadline)
                p=imported_record(r,recipe,e)
                require(not p["parents"],"first generation provider unexpectedly dependent")
                providers.append(p);imported.append(p)
            initial=provider_context(providers)
            for generation in range(1,cfg["generations"]+1):
                wave=[];context=provider_context(providers);goals=wave_goals(generation)
                if not providers:
                    for t in goals:wave.append({"id":t["id"],"target":t,"status":"CONDITIONAL_NO_QUALIFIED_PROVIDERS","claims":OPEN})
                    rows.append({"generation":generation,"input_context":context,"records":wave,"new_providers":[]});continue
                new=[]
                for t in goals:
                    if time.monotonic()>=deadline-300:
                        wave.append({"id":t["id"],"target":t,"status":"DEFERRED_CONFIGURED_BUDGET","claims":OPEN});continue
                    if t["id"].startswith("exchange-v10-"):
                        root=graph.target_statement(t["root"],t["kind"])
                        if root:prepare_imports(stage,ov,[root["module"]],out/("imports-"+t["id"]+".log"),deadline)
                    # A materialized provider is kept in a disposable graph
                    # until every target in this wave has used the same menu.
                    graph.db.commit();snapshot=out/"wave-target.sqlite";shutil.copyfile(working,snapshot)
                    local=Graph(snapshot,existing=True)
                    try:
                        row=execute_target(stage,local,e,t,providers,out/(str(generation)+"-"+t["id"]),deadline,
                           materialize_result=len(new)<cfg["providers_per_generation"],overlay_path=ov,
                           generation=max([r["generation"] for r in providers]+[0])+1)
                    finally:local.db.close();snapshot.unlink(missing_ok=True)
                    wave.append(row)
                    if row.get("provider"):new.append(row["provider"])
                    if row.get("fatal_materialization"):raise ValueError("provider materialization aborted")
                admit_wave(providers,new)
                for p in new:
                    folder=out/(str(generation)+"-"+p["target"])/"provider"/"export"
                    graph.add_edges(folder/"edges.jsonl");graph.add_types(folder/"types.jsonl");graph.add_failures(folder/"type-failures.jsonl")
                providers.extend(new);rows.append({"generation":generation,"input_context":context,"records":wave,
                                                    "new_providers":[p["declaration"] for p in new]})
            final=provider_context(providers)
    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:
        errors.append({"reason":str(exc)[:1500]})
    finally:graph.db.close();working.unlink(missing_ok=True)
    write(out/"MSM_PROVIDER_EXCHANGE.json",{"schema":"OPICA_MSM_PROVIDER_EXCHANGE_V1","epoch":e,"waves":rows,
          "v10_imported":imported,"base_pool":pool,"base_recipes_sha256":digest(recipes),
          "initial_context":initial,"final_context":final,"errors":errors,"status":"EVIDENCE_ONLY","claims":OPEN})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","result","shared","base","executions","alternates","archives","out"):a.add_argument(n,type=Path)
    x=a.parse_args();exchange(x.stage,x.result,x.shared,x.base,x.executions,x.alternates,x.archives,x.out)
