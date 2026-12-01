"""Autonomous bounded R7 execution using the existing isolated OPICA worker.

Plans are data. Targets and menus are reproduced from the sealed policy, never
approved by a proposal. Compiler acceptance and complete closure checks are
separate from alternate-kernel qualification and project admission.
"""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from .common import HERE, REPO, AXIOMS, EDGES, digest, identity, load, loads, require, safe_output, sha, write, canonical
from .dependency_graph import Graph
from .target_freeze import base_targets,freeze
from ..opica_composition.contracts import TargetSpec,WorkerConfig,SearchBudget
from ..opica_composition.executor import lean_name,lean_string,run_worker,worker_capability,worker_environment,native_resource_failure,_lean_error_messages
from ..opica_composition.inventory import expression_hash
from ..opica_composition.proposals import validate_plan,used_constant_ids
from ..opica_composition.canonical import ContractError

def worker_config(stage,budget):
    prefix=Path(subprocess.check_output(["lean","--print-prefix"],cwd=stage,text=True).strip()).resolve()
    paths=[str((stage/Path(x)).resolve()) for x in subprocess.check_output(
        ["lake","env","printenv","LEAN_PATH"],cwd=stage,text=True).strip().split(os.pathsep) if x]
    paths=[x for x in paths if Path(x).is_dir()]
    require(paths and str((stage/".lake/build/lib/lean").resolve()) in paths,"invalid worker import paths")
    data={k:v for k,v in budget.to_dict().items() if k!="schema"}
    return WorkerConfig(str(prefix/"bin/lean"),str(prefix),list(dict.fromkeys(paths)),production=True,budget=data)

def lean_json(x):
    return lean_string(canonical(x).decode().rstrip("\n"))

def source(frozen,plan,*,consumer=False,write_members=True,result_name="OpicaAttempt.result"):
    target=TargetSpec.from_dict(frozen["target"])
    validate_plan(plan,SearchBudget.from_dict(frozen["budget"]))
    require(set(used_constant_ids(plan))<=set(target.allowed_constants),"plan escaped frozen menu")
    imports=target.imports
    for n in imports:lean_name(n)
    lean_name(target.declaration)
    table=frozen["constant_table"]
    require({r["id"]:r["declaration"] for r in table}==target.allowed_constants,"constant table drift")
    for r in table:lean_name(r["declaration"]);lean_name(r["module"])
    prefixes=load(HERE/"TARGETS.json")["forbidden_prefixes"]
    args="`"+target.declaration+" "+lean_string(target.target_kind)
    if consumer:
        return ("import OpicaAttempt\nimport CandidateAudit\nrun_cmd OPICAUnifiedR7.Candidate.runConsumer "
            +args+" "+lean_json(target.forbidden_constants)+" "+lean_json(prefixes)+"\n")
    require(result_name=="OpicaAttempt.result" or re.fullmatch(r"R8Provider_[0-9a-f]{32}\.result",result_name),"unreviewed provider name")
    command="runAttempt " if result_name=="OpicaAttempt.result" else "runNamedAttempt `"+result_name+" "
    return ("".join("import "+n+"\n" for n in imports)+"import CandidateAudit\n"
            +"run_cmd OPICAUnifiedR7.Candidate."+command+args+" "+lean_json(plan)+" "
            +lean_json(table)+" "+lean_json(target.forbidden_constants)+" "+lean_json(prefixes)+" "+("true" if write_members else "false")+"\n")

def checked_run(worker,output,filename,body,budget,marker):
    (output/filename).write_text(body,encoding="utf-8",newline="\n")
    native=run_worker(worker,output,filename,filename.removesuffix(".lean")+".olean",budget)
    if native["exit_code"]!=0 or native["resource_status"]:
        # Only a source-positioned diagnostic from the trusted worker can
        # classify an application rejection. Never label an OOM/import/ABI
        # failure as a mathematical negative.
        status="RESOURCE_EXHAUSTED" if native["resource_status"] else "TYPE_OR_ENVIRONMENT_REJECTED"
        if not native_resource_failure(native):
            messages=_lean_error_messages((output/(filename+".log")).read_text(encoding="utf-8",errors="replace"),output,filename)
            if any(x.startswith(("TYPE_REJECTED_THIS_APPLICATION:","R7 forbidden transitive dependency",
                    "R7 hidden unconditional RH dependency","R7 forbidden axiom","R7 forbidden structural axiom")) for x in messages):
                status="SCOPED_APPLICATION_REJECTED"
        return {"status":status,"native":native}
    values=[]
    with (output/(filename+".log")).open("rb") as stream:
        for line in stream:
            if line.startswith(marker+b"\t"):
                values.append(loads(line.split(b"\t",1)[1]))
    require(len(values)==1 and (output/(filename.removesuffix(".lean")+".olean")).is_file(),
            "missing actual compiler result")
    return {"status":"STOCK_KERNEL_PASS","native":native,"result":values[0]}

def read_members(directory,*,prefix="closure-"):
    files=sorted(directory.glob(prefix+"*.jsonl"),key=lambda p:int(p.stem.removeprefix(prefix)))
    require(files and [p.name for p in files]==[prefix+str(i)+".jsonl" for i in range(len(files))],
            "incomplete closure shard inventory")
    seen=set();previous=""
    from .common import rows
    for path in files:
        for n in rows(path):
            require(isinstance(n,str) and previous<n,"unsorted or duplicate compiler closure member")
            seen.add(n);previous=n
    return seen

def full_closure(graph,record,frozen,compiler_members):
    require(record["schema"]=="OPICA_R7_CANDIDATE_V1" and record["name"]=="OpicaAttempt.result","wrong result identity")
    target=TargetSpec.from_dict(frozen["target"])
    require(expression_hash(record["type_expression"])==target.expected_type_hash
            and set(record["axioms"])<=AXIOMS,"candidate type/axioms differ")
    expression_hash(record["proof_expression"])
    seeds={n for channel in EDGES for n in record[channel]}
    members=graph.closure_many(seeds)
    require(graph.check_closed(members),"candidate closure incomplete")
    denied=set(target.forbidden_constants)
    prefixes=load(HERE/"TARGETS.json")["forbidden_prefixes"]
    require(not members&denied and not any(n.startswith(p) for n in members for p in prefixes),
            "forbidden transitive proof dependency")
    require(compiler_members==members|{"OpicaAttempt.result"} and len(compiler_members)==record["count"],
            "actual compiler closure membership and indexed closure disagree")
    provider_nodes=sorted(n for n in members if re.fullmatch(r"R8Provider_[0-9a-f]{32}\.result",n))
    expanded={"provider_nodes":provider_nodes,"expanded_candidate_count":len(members)+1-len(provider_nodes),
              "provider_cost_policy":"ALL_TRANSITIVE_PROVIDER_BODY_DEPENDENCIES_COUNTED"}
    if target.target_kind=="value":
        return {**expanded,"baseline_count":None,"candidate_count":len(members)+1,"removed":[],"added":[],
                "strict_reduction":False,"candidate_membership_sha256":digest(sorted(members)),
                "comparison":"NEW_PROPOSITION_NO_BASELINE"}
    baseline=graph.closure(target.declaration)
    require(graph.check_closed(baseline),"incomplete comparable baseline")
    return {**expanded,"baseline_count":len(baseline),"candidate_count":len(members)+1,
            "removed":sorted(baseline-{target.declaration}-members),
            "added":sorted(members-baseline),"strict_reduction":len(members)+1<len(baseline),
            "candidate_membership_sha256":digest(sorted(members))}

def run(stage,stage_receipt,products,out,tmpfs,lane):
    stage=stage.resolve();out=safe_output(out);tmpfs=tmpfs.resolve()
    frozen_epoch=load(products/"EPOCH_MANIFEST.json")
    receipt=load(stage_receipt)
    require(frozen_epoch["head"]==identity()["head"] and frozen_epoch["tree"]==identity()["tree"]
            and frozen_epoch["effective_source_digest"]==digest(receipt["files"]),"execution stage differs from compiler atlas")
    from .transport import verify
    verify(products)
    capsule=(products/"CAPSULE.json").is_file()
    if capsule:
        from .graph_capsule import verify_capsule
        require(lane!="all","capsule is target-specific")
        verify_capsule(products,products.parent/"r7-authority/GLOBAL_FREEZE.json",lane)
    working=out/"working-graph.sqlite"
    shutil.copyfile(products/"graph.sqlite",working)
    graph=Graph(working,existing=True)
    results=load(products/"CAMPAIGN_RESULTS.json")
    providers=[]
    if frozen_epoch.get("generation"):
        from .provider_registry import verify_inventory
        providers=load(products/"PROVIDER_REGISTRY.json")["records"]
        verify_inventory(graph,frozen_epoch,providers)
        for r in providers:
            file=stage/"r8_provider_overlay"/(r["module"]+".lean")
            require(file.is_file() and sha(file)==r["source_sha256"] and file.read_text(encoding="utf-8")==source(r["recipe"]["frozen"],r["recipe"]["plan"],result_name=r["declaration"],write_members=False),"materialized provider source differs")
    policies={r["id"]:r for r in base_targets(frozen_epoch.get("generation",0))}
    selected=[p for p in results if p["id"]==lane] if lane!="all" else results
    require(selected,"unknown research lane")
    config=load(HERE/"SEARCH_BUDGETS.json")
    from .resource_guard import remaining
    deadline=time.monotonic()+remaining(config["qualification_seconds"])
    outcomes=[];attempts=0
    from .journal_adapter import Journal,replay as replay_journal
    journal=Journal(out/"RESEARCH_JOURNAL.jsonl")
    journal.append("CAMPAIGN_LANE_STARTED",{"epoch":frozen_epoch,"lane":lane})
    try:
        for plan_record in selected:
            task=plan_record["id"]
            if "frozen" not in plan_record:
                outcomes.append({"target":task,"status":"BLOCKED_TARGET_EXPORT"});continue
            if capsule:
                from .graph_capsule import frozen_inputs
                recomputed,inventory,grammar,budget=frozen_inputs(graph,plan_record,frozen_epoch,policies[task])
            else:
                recomputed,inventory,grammar,budget,_,_=freeze(graph,frozen_epoch,policies[task],providers)
            require(digest(recomputed)==plan_record["freeze_sha256"] and recomputed==plan_record["frozen"],
                    "menu recomputation differs")
            frozen=recomputed;target=TargetSpec.from_dict(frozen["target"])
            require(plan_record["target"]==target.to_dict(),"target policy drift")
            worker=worker_config(stage,budget);worker_capability(worker)
            env_before=worker_environment(worker)
            write(out/f"{task}-freeze.json",{"frozen":frozen,"worker":env_before})
            # The independent compiler type export happens before any plan
            # executes, so the proposer never chooses its own goal.
            scratch=tmpfs/task;scratch.mkdir(exist_ok=False)
            freeze_dir=scratch/"freeze";freeze_dir.mkdir()
            frozen_source="import "+lean_name(target.module)+"\nimport CandidateAudit\nrun_cmd OPICAUnifiedR7.Candidate.exportFrozenTarget `"+lean_name(target.declaration)+" "+lean_string(target.target_kind)+"\n"
            frozen_result=checked_run(worker,freeze_dir,"TargetFreeze.lean",frozen_source,budget,b"OPICA_TARGET")
            shutil.copytree(freeze_dir,out/f"{task}-type-freeze")
            if frozen_result["status"]!="STOCK_KERNEL_PASS" or expression_hash(frozen_result["result"])!=target.expected_type_hash:
                outcomes.append({"target":task,"status":"BLOCKED_INDEPENDENT_TYPE_FREEZE"});shutil.rmtree(scratch);continue
            candidates=list(plan_record["candidates"])
            require(len(candidates)<=budget.candidates,"oversized frozen candidate menu")
            require(len({row["action_id"] for row in candidates})==len(candidates),"duplicate candidate plan")
            if candidates and not plan_record["bounded_menu_complete"]:
                outcomes.append({"target":task,"status":"RETRIEVAL_BUDGET_EXHAUSTED","scope":"PARTIAL_MENU_NOT_GLOBAL_NEGATIVE",
                                 "provenance":plan_record["provenance"]})
            if not candidates:
                outcomes.append({"target":task,"status":"NO_MATCH_IN_GRAMMAR" if plan_record["bounded_menu_complete"] else "RESOURCE_EXHAUSTED",
                                 "scope":"BOUNDED_RETRIEVAL_ONLY","provenance":plan_record["provenance"]});shutil.rmtree(scratch);continue
            seen={c["action_id"] for c in candidates}
            feedback_round=0
            # Python list iteration includes newly appended restricted plans.
            # The original exact target and menu remain unchanged.
            for i,candidate in enumerate(candidates):
                if i>=config["maximum_attempts_per_target"] or time.monotonic()+budget.wall_seconds*3+60>=deadline:
                    outcomes.append({"target":task,"status":"DEADLINE_OR_ATTEMPT_BUDGET","remaining":len(candidates)-i});break
                attempts+=1
                cid=candidate["action_id"];plan=candidate["term_plan"]
                from ..opica_composition.canonical import digest as opica_digest
                require(cid==opica_digest(plan,domain="OPICA_BOUNDED_COMPOSITION_PLAN_V1"),"candidate plan identity differs")
                item={"target":task,"candidate":cid,"plan":plan,"freeze_sha256":digest(frozen)}
                journal.append("ATTEMPT_STARTED",{"target":task,"candidate":cid,"freeze":digest(frozen)})
                work=scratch/f"attempt-{i:04d}";work.mkdir()
                try:
                    body=source(frozen,plan)
                    first=work/"producer";first.mkdir()
                    result=checked_run(worker,first,"OpicaAttempt.lean",body,budget,b"R7_CANDIDATE")
                    item["producer_status"]=result["status"]
                    if result["status"]!="STOCK_KERNEL_PASS":
                        item["status"]=result["status"]
                    else:
                        # Fresh worker process and fresh output; no inherited
                        # candidate .olean. A third process imports this result.
                        second=work/"independent";second.mkdir()
                        replay=checked_run(worker,second,"OpicaAttempt.lean",body,budget,b"R7_CANDIDATE")
                        item["independent_status"]=replay["status"]
                        if replay["status"]!="STOCK_KERNEL_PASS":
                            item["status"]="BLOCKED_INDEPENDENT_REPLAY"
                        else:
                            require(result["result"]==replay["result"],"independent proof export differs")
                            actual=read_members(second)
                            require(read_members(first)==actual,"fresh compiler closure differs")
                            # The consumer writes its own closure files in the same directory.
                            for file in second.glob("closure-*.jsonl"):file.rename(second/("replay-"+file.name))
                            consumer=checked_run(worker,second,"OpicaConsumer.lean",source(frozen,plan,consumer=True),budget,b"R7_CANDIDATE")
                            require(consumer["status"]=="STOCK_KERNEL_PASS" and consumer["result"]==replay["result"],
                                    "independent expected-type consumer differs")
                            require(read_members(second)==actual,"consumer closure differs")
                            if capsule and any(graph.origin(n) is None for n in actual-{"OpicaAttempt.result"}):
                                missing=sorted(n for n in actual-{"OpicaAttempt.result"} if graph.origin(n) is None)
                                write(work/"CAPSULE_BOUNDARY.json",{"status":"REQUIRES_FULL_GRAPH_REPLAY","missing":missing,
                                      "candidate":cid,"authority":"COMPILER_CLOSURE_OBSERVED_NOT_QUALIFIED"})
                                raise ValueError("CAPSULE_BOUNDARY_REQUIRES_FULL_GRAPH_REPLAY")
                            compare=full_closure(graph,replay["result"],frozen,actual)
                            item["closure"]={k:v for k,v in compare.items() if k not in {"removed","added"}}
                            item["compiler_result_sha256"]=digest(replay["result"])
                            item["proof_expression_sha256"]=expression_hash(replay["result"]["proof_expression"])
                            item["type_expression_sha256"]=expression_hash(replay["result"]["type_expression"])
                            write(work/"closure.json",compare)
                            item["status"]=(("STOCK_REPLAY_ALTERNATIVE_TERMINAL" if frozen["target_policy"].get("terminal_candidate") else
                                "STOCK_REPLAY_NEW_CONDITIONAL" if frozen["target_policy"]["objective"].startswith("new-conditional") or frozen["target_policy"]["objective"] in {"new-source-independent-generalization","reopen-r002-conditional"} else
                                "STOCK_REPLAY_NEW_PROPOSITION") if target.target_kind=="value" else
                                "STOCK_REPLAY_COMPRESSED_CANDIDATE" if compare["strict_reduction"] else "STOCK_REPLAY_NO_COMPRESSION")
                            item["alternate_kernel"]="PENDING"
                            item["proof_acceptance"]=False
                    require(worker_environment(worker)==env_before,"worker imports changed")
                except (ValueError,OSError,KeyError,ContractError,subprocess.SubprocessError) as exc:
                    item["status"]="CAPSULE_BOUNDARY_DEFERRED" if str(exc)=="CAPSULE_BOUNDARY_REQUIRES_FULL_GRAPH_REPLAY" else "UNRESOLVED_OR_REJECTED"
                    item["reason"]=str(exc)[:1200]
                # Every outcome is durably checkpointed before reclaiming tmpfs.
                artifact=out/f"{task}-attempt-{i:04d}"
                shutil.copytree(work,artifact)
                item["artifact"]=artifact.name
                write(artifact/"result.json",item)
                from .transport import seal as seal_attempt
                seal_attempt(artifact)
                outcomes.append(item)
                journal.append("ATTEMPT_FINISHED",{"target":task,"candidate":cid,"status":item["status"],"receipt":sha(artifact/"result.json"),
                    "attempt_manifest_sha256":sha(artifact/"TRANSPORT_MANIFEST.json")})
                shutil.rmtree(work)
                if item["status"].startswith("STOCK_REPLAY") and feedback_round<config["maximum_feedback_rounds"] \
                        and i+1<config["maximum_attempts_per_target"] and time.monotonic()+budget.wall_seconds*4+60<deadline:
                    from .feedback import next_menu
                    used=set(used_constant_ids(plan))
                    costs={cid:len(graph.closure(target.allowed_constants[cid])) for cid in used}
                    extra,feedback=next_menu(frozen,inventory,grammar,budget,used,costs,seen,feedback_round)
                    feedback_round+=1
                    journal.append("ADAPTIVE_SUBMENU",{"target":task,"parent_candidate":cid,
                                   "round":feedback_round,"receipt":feedback})
                    write(out/f"{task}-feedback-{feedback_round:02d}.json",{"parent":cid,"receipt":feedback,"plans":extra})
                    candidates.extend(extra)
                    if feedback.get("complete_submenu") is False:
                        outcomes.append({"target":task,"status":"FEEDBACK_BUDGET_EXHAUSTED","receipt":feedback})
            shutil.rmtree(scratch)
    finally:
        graph.db.close()
        working.unlink()
        journal.append("LANE_HARVEST",{"outcomes":len(outcomes),"attempts":attempts})
        journal.close()
        replay_receipt=replay_journal(out/"RESEARCH_JOURNAL.jsonl")
        from .work_ledger import validate
        ledger=validate(out/"RESEARCH_JOURNAL.jsonl",frozen_epoch,lane)
        write(out/"EXECUTION_RESULTS.json",{"schema":"OPICA_R8_EXECUTION_V1","epoch":frozen_epoch,"work_ledger":ledger,
             "lane":lane,"attempts":attempts,"outcomes":outcomes,"journal_replay":replay_receipt,
             "input_scope":"TARGET_CAPSULE" if capsule else "FULL_GRAPH","accepted_compressions":[],
             "project_admission":"OPEN","alternate_kernel_required":True})
        from .transport import seal
        seal(out)
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    for key in ("stage","stage_receipt","products","out","tmpfs"):ap.add_argument(key,type=Path)
    ap.add_argument("lane");a=ap.parse_args();run(a.stage,a.stage_receipt,a.products,a.out,a.tmpfs,a.lane)
