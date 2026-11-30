"""Bounded general provider generations over real qualified candidate recipes."""
from __future__ import annotations
import argparse
import os
import shutil
import subprocess
import time
from pathlib import Path
from .common import HERE,REPO,identity,load,require,digest,sha,write,safe_output,local
from .dependency_graph import Graph
from .provider_registry import candidates,provider_identity,proposition_modules,verify_inventory
from .provider_materialize import materialize
from .transport import verify,seal,graph_fingerprint
from .compiler_export import run
from .campaign import discover
from .target_freeze import base_targets
from .resource_guard import remaining
from ..opica_composition.proposals import used_constant_ids

def register_source(stage,overlay,module,source):
    file=overlay/(module+".lean");raw=Path(source).read_bytes()
    if file.is_file():require(file.read_bytes()==raw,"generation source substitution");return
    file.write_bytes(raw)
    with (stage/"lakefile.toml").open("ab") as stream:
        stream.write(('\n[[lean_lib]]\nname = "'+module+'"\nsrcDir = "r8_provider_overlay"\n').encode())

def prepare_imports(stage,overlay,modules,log,deadline):
    props=proposition_modules()
    for name in sorted(set(modules)):
        if name in props:register_source(stage,overlay,name,REPO/props[name]["path"])
        elif name=="Calibration":register_source(stage,overlay,name,REPO/"verification/opica-round7/Calibration.lean")
    build=[m for m in sorted(set(modules)) if local(m) or (overlay/(m+".lean")).is_file()]
    require(run(stage,["lake","build",*build,"CandidateAudit","UnifiedExport","ComparatorTarget"],log,
                max(1,min(1800,int(deadline-time.monotonic()))))==0,"generation import build failed")

def execute(stage,products,executions,alternates,out,early_products=None,early_executions=None,early_alternates=None):
    verify(products);base_epoch=load(products/"EPOCH_MANIFEST.json")
    require({k:base_epoch[k] for k in identity()}==identity(),"generation source differs")
    out=safe_output(out);stage=stage.resolve();budget=load(HERE/"SEARCH_BUDGETS.json")["general_provider"]
    if base_epoch.get("scope")=="PRODUCTION_CANARY_ONLY":budget={**budget,"generations":1,"providers_per_generation":1}
    deadline=time.monotonic()+remaining(budget["seconds"])
    recipes,rejected=candidates(products,executions,alternates);registry=[];waves=[]
    if early_products is not None:
        from .qualification_audit import groups
        try:
            more,errors=candidates(early_products,early_executions,groups(early_alternates),products)
            rejected.extend(errors)
            seen_proofs={(r["type_sha256"],r["proof_expression_sha256"],r["membership_sha256"]) for r in recipes}
            for r in more:
                k=(r["type_sha256"],r["proof_expression_sha256"],r["membership_sha256"])
                if k not in seen_proofs:recipes.append(r);seen_proofs.add(k)
        except (ValueError,OSError,KeyError,TypeError) as exc:
            rejected.append({"stage":"early-provider-intake","reason":str(exc)[:1200]})
    initial_recipes=list(recipes)
    write(out/"INITIAL_PROVIDER_RECIPES.json",{"epoch":base_epoch,"recipes":initial_recipes,"RH":"OPEN"})
    config=stage/"lakefile.toml";original=config.read_bytes()
    overlay=stage/"r8_provider_overlay";overlay.mkdir(exist_ok=False)
    working=out/"working.sqlite";shutil.copyfile(products/"graph.sqlite",working);g=Graph(working,existing=True)
    seen=set();stopping="NO_QUALIFIED_PROVIDERS"
    try:
        for name in ("CandidateAudit","UnifiedExport","ComparatorTarget"):
            register_source(stage,overlay,name,REPO/"verification/opica-round7"/(name+".lean"))
        for generation in range(1,budget["generations"]+1):
            if not recipes:break
            if deadline-time.monotonic()<600:stopping="GENERATION_DEADLINE";break
            folder=out/f"generation-{generation:02d}";folder.mkdir()
            accepted=[];stop_rows=[]
            # One provider per exact originating type; aliases cannot inflate the inventory.
            types={r["type_sha256"] for r in registry}
            for recipe in recipes:
                if len(accepted)>=budget["providers_per_generation"]:break
                pid=provider_identity(recipe)
                if pid in seen or recipe["type_sha256"] in types:continue
                if deadline-time.monotonic()<600:break
                seen.add(pid);work=folder/("provider-"+pid[:32]);work.mkdir()
                try:
                    prepare_imports(stage,overlay,recipe["frozen"]["target"]["imports"],work/"imports.log",deadline)
                    # Isolate each graph mutation until every compiler check succeeds.
                    trial=work/"trial.sqlite";g.db.commit();shutil.copyfile(working,trial)
                    tg=Graph(trial,existing=True)
                    try:record=materialize(stage,overlay,tg,recipe,work/"materialized",generation,deadline)
                    finally:tg.db.close()
                    g.db.close()
                    # Atomic replacement preserves the previous graph until the trial is complete.
                    try:
                        os.replace(trial,working)
                    finally:
                        g=Graph(working,existing=True)
                    registry.append(record);accepted.append(record["declaration"]);types.add(record["type_sha256"])
                except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError) as exc:
                    # Do not continue with a potentially installed but unregistered provider.
                    failed_module="R8Provider_"+pid[:32]
                    require(not (overlay/(failed_module+".lean")).exists()
                            and not any(x.is_file() and x.name.split(".")[0]==failed_module
                                        for x in (stage/".lake/build").rglob("*")),
                            "failed provider overlay remains; generation must abort")
                    stop_rows.append({"provider":pid,"reason":str(exc)[:1500]})
                    (work/"trial.sqlite").unlink(missing_ok=True)
            if not accepted:
                waves.append({"generation":generation,"status":"NO_NEW_MATERIALIZED_PROVIDER","rejected":stop_rows})
                stopping="NO_NEW_MATERIALIZED_PROVIDER";break
            epoch={**base_epoch,"generation":generation,"parent_generation_sha256":digest(waves[-1]) if waves else digest(base_epoch),
                    "provider_registry_sha256":digest(registry)}
            verify_inventory(g,epoch,registry)
            policies=base_targets(generation)
            selected=[]
            for t in policies:
                statement=g.target_statement(t["root"],t.get("kind","type"))
                if statement is None:continue
                refs=set(statement.get("type_constants",[])) if t.get("kind")=="value" else g.type_constants(t["root"])
                score=max((len(refs&g.type_constants(n)) for n in accepted),default=0)
                selected.append((not t.get("require_new_provider",False),-score,t["id"]))
            ids={r[2] for r in sorted(selected)[:budget["targets_per_generation"]]}
            contacts,frontier,plans=discover(g,epoch,ids,registry)
            # The general generation is specifically a test of new provider use.
            for plan in plans:
                if "frozen" not in plan:continue
                f=plan["frozen"];provider_ids={k for k,n in f["target"]["allowed_constants"].items() if n in accepted}
                old=plan["candidates"]
                plan["candidates"]=[r for r in old if set(used_constant_ids(r["term_plan"]))&provider_ids]
                plan["generation_retrieval"]={"before":len(old),"using_new_provider":len(plan["candidates"]),"scope":"NEW_PROVIDER_ONLY"}
            prod=folder/"products";prod.mkdir();g.db.commit();shutil.copyfile(working,prod/"graph.sqlite")
            write(prod/"EPOCH_MANIFEST.json",epoch);write(prod/"PROVIDER_REGISTRY.json",{"records":registry,"RH":"OPEN"})
            write(prod/"CAMPAIGN_RESULTS.json",plans);write(prod/"GRAPH_FINGERPRINT.json",{"epoch":epoch,"sha256":graph_fingerprint(g)})
            write(prod/"GENERATION_DISCOVERY.json",{"contacts":contacts,"frontier":frontier,"scope":"BOUNDED_PROVIDER_DISCOVERY_ONLY"})
            seal(prod)
            results=folder/"executions";results.mkdir();attempted=[]
            for plan in plans:
                if plan.get("status")!="DISCOVERY_RETRIEVAL_ONLY":
                    stop_rows.append({"target":plan["id"],"reason":"GENERATION_DISCOVERY_BLOCKED"})
                    continue
                if not plan.get("bounded_menu_complete"):
                    # Preserve and execute actual candidates from an incomplete discovery.
                    stop_rows.append({"target":plan["id"],"reason":"GENERATION_DISCOVERY_INCOMPLETE"})
                if not plan.get("candidates"):continue
                if deadline-time.monotonic()<600:
                    stopping="GENERATION_DEADLINE"
                    stop_rows.append({"target":plan["id"],"reason":"GENERATION_DEADLINE"})
                    break
                target=plan["id"];work=folder/("build-"+target);work.mkdir()
                try:
                    prepare_imports(stage,overlay,plan["frozen"]["target"]["imports"],work/"imports.log",deadline)
                    command=["bash",str(REPO/"verification/opica-round7/isolated_worker.sh"),"generation",str(stage),target,str(prod),str(results/target)]
                    require(run(REPO,command,work/"worker.log",max(1,min(1500,int(deadline-time.monotonic()-300))))==0,"generation stock worker blocked")
                    attempted.append(target)
                except (ValueError,OSError,KeyError,subprocess.SubprocessError) as exc:stop_rows.append({"target":target,"reason":str(exc)[:1000]})
            from .alternate import qualify
            alt=folder/"alternate"
            qualify(stage,prod,results,alt,specialized=False,time_limit=max(1,min(1800,int(deadline-time.monotonic()))))
            recipes,errors=candidates(prod,results,[alt]);rejected.extend(errors)
            q=load(alt/"ALTERNATE_RESULTS.json")["results"]
            using=[r for r in q if r.get("alternate_kernel")=="PASS" and set(r.get("closure",{}).get("provider_nodes",[]))&set(accepted)]
            # Only actually used qualified new providers can seed another wave.
            qualified_keys={(r["target"],r["candidate"]) for r in using}
            recipes=[r for r in recipes if (r["origin_target"],r["candidate"]) in qualified_keys]
            wave={"generation":generation,"epoch":epoch,"providers":accepted,"targets":sorted(ids),
                "attempted":attempted,"qualified_using_new_provider":using,"rejected":stop_rows,
                "status":"BOUNDED_PROVIDER_GENERATION_EXECUTED","RH":"OPEN"}
            waves.append(wave);write(folder/"GENERATION.json",wave)
            stopping="BOUNDED_GENERATIONS" if not stop_rows else "PARTIAL_GENERATION"
            if not recipes:break
    finally:
        g.db.close();working.unlink(missing_ok=True)
        config.write_bytes(original);shutil.rmtree(overlay)
        obj=stage/".lake/build"
        for f in obj.rglob("*") if obj.exists() else ():
            if f.is_file() and f.name.startswith("R8Provider_"):f.unlink()
    write(out/"PROVIDER_GENERATIONS.json",{"schema":"OPICA_R8_GENERAL_GENERATIONS_V1","epoch":base_epoch,
        "registry":registry,"waves":waves,"rejected":rejected,"stopping_reason":stopping,"RH":"OPEN",
        "authority":"EXACT_PROVIDER_COMPOSITIONS_ONLY"})
    seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","products","executions","alternates","out"):a.add_argument(n,type=Path)
    a.add_argument("--early-products",type=Path);a.add_argument("--early-executions",type=Path);a.add_argument("--early-alternates",type=Path)
    x=a.parse_args();execute(x.stage,x.products,x.executions,sorted(x.alternates.iterdir()) if x.alternates.is_dir() else [],x.out,
                            x.early_products,x.early_executions,x.early_alternates)
