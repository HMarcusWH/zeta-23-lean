"""Run a real isolated alternate-kernel check for independently replayed candidates.

A fresh candidate-specific staged overlay is made from the authenticated source.
Only the trusted evaluator constructs Lean files. The old math sources and
historical comparator contracts are not edited. Failure never promotes a proof.
"""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import time
from .common import local, HERE, REPO, load, require, safe_output, sha, write
from .research_controller import source,lean_json
from ..opica_composition.executor import lean_name,lean_string
from ..opica_composition.contracts import TargetSpec
from .compiler_export import run
from .transport import verify

def check_log(path):
    lines=[x.strip() for x in path.read_text(encoding="utf-8",errors="replace").splitlines()]
    marks=["Running nanoda kernel on solution","nanoda kernel accepts the solution",
           "Running Lean default kernel on solution","Lean default kernel accepts the solution",
           "Your solution is okay!"]
    positions=[[i for i,x in enumerate(lines) if x==m] for m in marks]
    require(all(len(p)==1 for p in positions),"missing or repeated alternate kernel verdict")
    hits=[p[0] for p in positions]
    require(hits==sorted(hits),"alternate kernel verdict out of order")
    require(any("Exporting #[" in x and "r7_candidate" in x and "R7Solution" in x for x in lines),"wrong comparator export")
    require(not any("kernel rejected the solution" in x or "Illegal axiom detected" in x for x in lines),"kernel rejection")

def qualify(stage,products,executions,out,group=None,groups=6,*,specialized=True,time_limit=None,full_products=None,authority=None):
    out=safe_output(out);stage=stage.resolve();verify(products)
    from .checker_environment import configure
    configure(stage,out/"CHECKER_ENVIRONMENT.json")
    profile=load(HERE/"SEARCH_BUDGETS.json");plans={p["id"]:p for p in load(products/"CAMPAIGN_RESULTS.json")}
    epoch=load(products/"EPOCH_MANIFEST.json")
    full=full_products or products
    if full_products is not None:
        verify(full)
        require(load(full/"EPOCH_MANIFEST.json")==epoch,"early/full qualification epoch differs")
        require(authority is not None and authority.is_file(),"early independent authority absent")
        a=load(authority)
        require(a["epoch"]==epoch and a["products_manifest_sha256"]==sha(products/"TRANSPORT_MANIFEST.json")
                and a["graph_sha256"]==load(products/"GRAPH_FINGERPRINT.json")["sha256"],"early discovery authority differs")
        from .common import digest
        require({r["target"]:r["plan_sha256"] for r in a["targets"]}=={n:digest(r) for n,r in plans.items()},
                "early independent menu population differs")
    from .dependency_graph import Graph
    from .transport import graph_fingerprint
    graph=Graph(full/"graph.sqlite",existing=True)
    try:require(graph_fingerprint(graph)==load(full/"GRAPH_FINGERPRINT.json")["sha256"],"qualification graph identity differs")
    finally:graph.db.close()
    target_ids=sorted(plans)
    require(group is None or type(group)is int and 0<=group<groups,"invalid alternate group")
    assigned=set(target_ids if group is None else [t for i,t in enumerate(target_ids) if i%groups==group])
    outcomes=[];rejected=[]
    for folder in sorted(executions.iterdir()):
        receipt=folder/"EXECUTION_RESULTS.json"
        if not receipt.is_file():continue
        from .journal_adapter import verify_execution
        try:
            execution=verify_execution(folder,load(products/"EPOCH_MANIFEST.json"))
        except (ValueError,OSError,KeyError,TypeError) as exc:
            rejected.append({"artifact":folder.name,"status":"REJECTED_EXECUTION_TRANSPORT","reason":str(exc)[:1500]})
            continue
        if execution["lane"] not in assigned:continue
        for row in execution["outcomes"]:
            if row.get("status") in {"STOCK_REPLAY_COMPRESSED_CANDIDATE","STOCK_REPLAY_NO_COMPRESSION","STOCK_REPLAY_NEW_CONDITIONAL","STOCK_REPLAY_NEW_PROPOSITION","STOCK_REPLAY_ALTERNATIVE_TERMINAL"}:
                outcomes.append(row)
    from .qualification_queue import schedule
    cap=profile["maximum_alternate_candidates"] if full_products is None else profile["maximum_early_alternate_candidates"]
    per=profile["maximum_qualification_per_target"] if full_products is None else profile["maximum_early_qualification_per_target"]
    outcomes,deferred,queue=schedule(outcomes,cap,per)
    write(out/"QUALIFICATION_QUEUE.json",queue)
    results=[{**row,"alternate_kernel":"NOT_RUN_BUDGET","accepted_compression":False,
              "qualification_disposition":"DEFERRED_CONFIGURED_BUDGET"} for row in deferred]
    from .resource_guard import remaining
    seconds=profile["qualification_seconds"] if full_products is None else profile["early_qualification_seconds"]
    deadline=time.monotonic()+remaining(seconds if time_limit is None else min(time_limit,seconds))
    for i,row in enumerate(outcomes):
        if i>=cap or deadline-time.monotonic()<300:
            results.append({**row,"alternate_kernel":"NOT_RUN_BUDGET","accepted_compression":False,"qualification_disposition":"DEFERRED_CONFIGURED_BUDGET"});continue
        target=TargetSpec.from_dict(plans[row["target"]]["frozen"]["target"])
        frozen=plans[row["target"]]["frozen"]
        from ..opica_composition.canonical import digest as plan_digest
        require(row["freeze_sha256"]==plans[row["target"]]["freeze_sha256"] and
                row["candidate"]==plan_digest(row["plan"],domain="OPICA_BOUNDED_COMPOSITION_PLAN_V1"),"stale or changed candidate menu/plan")
        work=out/f"candidate-{i:03d}";work.mkdir()
        # The stage is disposable and source-locked by the surrounding workflow.
        # Only one candidate-specific overlay exists at a time.
        overlay=stage/"r7_candidate_comparator";overlay.mkdir(exist_ok=False)
        cfg=stage/"lakefile.toml";original=cfg.read_bytes()
        item={**row,"alternate_kernel":"FAILED_OR_BLOCKED","accepted_compression":False}
        try:
            audit_names=["CandidateAudit.lean","ComparatorTarget.lean"]
            if target.module=="Calibration":audit_names.append("Calibration.lean")
            registered=set()
            generation_stage=stage/"r8_provider_overlay"
            if generation_stage.is_dir():
                registered={p.stem for p in generation_stage.glob("*.lean")}
                audit_names=[name for name in audit_names if name.removesuffix(".lean") not in registered]
            for name in audit_names:
                shutil.copyfile(REPO/"verification/opica-round7"/name,overlay/name)
            if target.target_kind=="value" and target.module not in registered:
                from .provider_registry import proposition_modules
                shutil.copyfile(REPO/proposition_modules()[target.module]["path"],overlay/(target.module+".lean"))
            (overlay/"OpicaAttempt.lean").write_text(source(frozen,row["plan"],write_members=False),encoding="utf-8")
            args="`"+lean_name(target.declaration)+" "+lean_string(target.target_kind)
            (overlay/"R7Challenge.lean").write_text("import "+lean_name(target.module)+"\nimport ComparatorTarget\nrun_cmd OPICAUnifiedR7.Comparator.challenge "+args+"\n")
            (overlay/"R7Solution.lean").write_text("import OpicaAttempt\nimport ComparatorTarget\nrun_cmd OPICAUnifiedR7.Comparator.solution "+args+"\n")
            with cfg.open("ab") as stream:
                libraries=["CandidateAudit","ComparatorTarget","OpicaAttempt","R7Challenge","R7Solution"]
                if target.target_kind=="value" or target.module=="Calibration":libraries.insert(0,target.module)
                for name in libraries:
                    if name in registered:continue
                    stream.write(('\n[[lean_lib]]\nname = "'+name+'"\nsrcDir = "r7_candidate_comparator"\n').encode())
            # Replay actual source in the alternate environment before invoking Nanoda.
            from .recursive_provider import stock
            from .research_controller import full_closure
            from .dependency_graph import Graph
            from .common import digest
            from ..opica_composition.inventory import expression_hash
            imports=[m for m in target.imports if m!=target.module or target.target_kind!="value"]
            if target.target_kind=="value":
                from .provider_registry import proposition_modules
                imports+=proposition_modules()[target.module]["imports"]+[target.module]
            require(run(stage,["lake","build",*sorted(m for m in set(imports) if local(m) or m=="Calibration" or m.startswith(("R7Prop_","R8Provider_"))),"CandidateAudit","ComparatorTarget"],work/"imports.log",
                        max(1,min(3600,int(deadline-time.monotonic()))))==0,"alternate imports failed")
            fresh,members=stock(stage,work/"fresh-stock",source(frozen,row["plan"]),deadline)
            require(digest(fresh)==row["compiler_result_sha256"] and
                expression_hash(fresh["proof_expression"])==row["proof_expression_sha256"] and
                expression_hash(fresh["type_expression"])==row["type_expression_sha256"] and
                digest(sorted(members-{"OpicaAttempt.result"}))==row["closure"]["candidate_membership_sha256"],
                "alternate fresh stock proof/type/closure differs")
            # In particular, early-frontier results must reproduce their actual
            # closure on the complete principal graph before alternate admission.
            from .transport import graph_fingerprint
            graph=Graph(full/"graph.sqlite",existing=True)
            try:
                comparison=full_closure(graph,fresh,frozen,members)
                require({k:v for k,v in comparison.items() if k not in {"added","removed"}}==row["closure"],
                        "full graph closure replay differs")
                write(work/"full-graph-closure.json",comparison)
            finally:graph.db.close()
            item["fresh_stock_identity"]="PASS_EXACT"
            config=overlay/"comparator.json"
            write(config,{"challenge_module":"R7Challenge","solution_module":"R7Solution",
                   "theorem_names":["r7_candidate"],"permitted_axioms":sorted(target.allowed_axioms),"enable_nanoda":True})
            write(work/"overlay.json",{p.name:sha(p) for p in sorted(overlay.iterdir())})
            code=run(stage,["lake","comparator","--config",str(config.relative_to(stage))],work/"comparator.log",
                     max(1,int(deadline-time.monotonic())))
            require(code==0,"alternate comparator did not complete")
            check_log(work/"comparator.log")
            item["alternate_kernel"]="PASS";item["accepted_compression"]=row["closure"]["strict_reduction"]
            item["status"]=(("PROVED_ALTERNATIVE_TERMINAL_CANDIDATE" if row["status"]=="STOCK_REPLAY_ALTERNATIVE_TERMINAL" else
                "PROVED_NEW_CONDITIONAL" if row["status"]=="STOCK_REPLAY_NEW_CONDITIONAL" else "PROVED_NEW_PROPOSITION") if target.target_kind=="value" else
                "PROVED_COMPRESSED" if item["accepted_compression"] else "PROVED_NO_COMPRESSION")
            item["authority"]="EXACT_INDEPENDENT_PROPOSITION_ONLY" if target.target_kind=="value" else "EXACT_RECONSTRUCTION_TARGET_ONLY"
        except (ValueError,OSError,subprocess.SubprocessError) as e:
            item["reason"]=str(e)[:1200]
        finally:
            cfg.write_bytes(original);shutil.rmtree(overlay)
            # Never reuse candidate-local compiled objects across different goals.
            obj=stage/".lake/build"
            for path in obj.rglob("*") if obj.exists() else ():
                if path.is_file() and (path.name.split(".")[0] in {"CandidateAudit","ComparatorTarget","OpicaAttempt","R7Challenge","R7Solution"} or path.name.startswith("R7Prop_") or (target.module=="Calibration" and path.name.split(".")[0]=="Calibration")):
                    if path.name.split(".")[0] not in registered:path.unlink()
        write(work/"verdict.json",item);results.append(item)
    write(out/"ALTERNATE_RESULTS.json",{"schema":"OPICA_R7_ALTERNATE_RESULTS_V1","results":results,"rejected_executions":rejected,"epoch":epoch,"group":group,"assigned_targets":sorted(assigned),
          "qualified_compressions":[r for r in results if r.get("accepted_compression")],"RH":"OPEN"})
    # The completed first generation must survive interruption or corruption of recursion.
    from .transport import seal_first_generation,bind_recursive
    seal_first_generation(out)
    # The next generation receives only exact alternate-qualified recipes.
    # Actual recomposition stock/alternate evidence is separately sealed.
    from .recursive_provider import run_generations
    try:
        if specialized:
            run_generations(stage,products,plans,results,out/"generations")
            bind_recursive(out)
    except (ValueError,OSError,KeyError,subprocess.SubprocessError) as exc:
        write(out/"RECURSION_BLOCKER.json",{"status":"BLOCKED_RECURSIVE_EXECUTION","reason":str(exc)[:1500],"RH":"OPEN"})
    from .transport import seal
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for key in ("stage","products","executions","out"):a.add_argument(key,type=Path)
    a.add_argument("--group",type=int);a.add_argument("--full-products",type=Path);a.add_argument("--authority",type=Path)
    a.add_argument("--no-specialized",action="store_true")
    x=a.parse_args();qualify(x.stage,x.products,x.executions,x.out,x.group,specialized=not x.no_specialized,
                            full_products=x.full_products,authority=x.authority)
