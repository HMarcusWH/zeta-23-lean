"""Bounded authenticated provider substitution, without importing prior candidate objects.

The initial provider must have both independent stock and alternate-kernel
qualification. Every descendant is reconstructed from the original recipe,
rechecked twice from fresh compiler outputs, audited against the actual graph,
and independently exported to the alternate kernel before another generation.
This is proof-body substitution, not unconstrained theorem invention.
"""
from __future__ import annotations
from collections import deque
from pathlib import Path
import shutil
import subprocess
import time
import os
import re
from .common import local, HERE, REPO, digest, load, loads, require, safe_output, sha, write
from .dependency_graph import Graph
from .research_controller import full_closure, lean_json, read_members
from .compiler_export import run
from ..opica_composition.executor import lean_name, lean_string
from ..opica_composition.contracts import TargetSpec,SearchBudget
from ..opica_composition.proposals import validate_plan,used_constant_ids
from .transport import verify,seal

def path_routes(graph,start,targets,max_hops,cap,forbidden):
    """Bounded value-edge paths; no type-only contact or aliases as evidence."""
    queue=deque([(start,)]);seen={(start,)};found=[];steps=0;truncated=False
    while queue and len(found)<cap and steps<512:
        path=queue.popleft();steps+=1
        if len(path)>1 and path[-1] in targets:found.append(path)
        if len(path)-1>=max_hops:continue
        neighbors=list(graph.db.execute("SELECT e.src FROM edge e JOIN node n ON n.name=e.src WHERE e.dst=? AND e.channel='value_refs' AND n.kind='THEOREM' AND n.complete=1 AND n.visible=1 ORDER BY e.src LIMIT 257",(path[-1],)))
        if len(neighbors)>256:truncated=True
        for n, in neighbors[:256]:
            if n in path or n in forbidden:continue
            origin=graph.origin(n)
            if not origin or not (origin[0].startswith(("Zeta23.","Zeta23Arithmetic.","Zeta23WindowArithmetic.")) or os.environ.get("R7_CANARY")=="1" and origin[0]=="Calibration"):continue
            try:lean_name(n);lean_name(origin[0])
            except ValueError:continue
            nxt=(*path,n)
            if nxt not in seen:seen.add(nxt);queue.append(nxt)
    return found,{"visited_paths":steps,"unvisited_paths":len(queue),"scope":"BOUNDED_DIRECT_VALUE_PATHS","adjacency_truncated":truncated,"complete":not queue and not truncated}

def source(graph,provider,downstream,plan,path,*,write_members):
    first=TargetSpec.from_dict(provider["target"]);last=TargetSpec.from_dict(downstream["target"])
    require(first.target_kind==last.target_kind=="type" and path[0]==first.declaration and path[-1]==last.declaration,
            "provider or destination statement mismatch")
    require(2<=len(path)<=7 and len(path)==len(set(path)),"provider path bound or cycle")
    validate_plan(plan,SearchBudget.from_dict(provider["budget"]))
    require(set(used_constant_ids(plan))<=set(first.allowed_constants),"provider escaped original menu")
    require({r["id"]:r["declaration"] for r in provider["constant_table"]}==first.allowed_constants,"provider table drift")
    imports=set(first.imports)|set(last.imports)
    for a,b in zip(path,path[1:]):
        info=graph.origin(b)
        require(info and info[1]=="THEOREM" and a in graph.value_contacts(b),"not an actual theorem proof-body edge")
        imports.add(info[0])
    imports=sorted(lean_name(n) for n in imports)
    denied=sorted(set(first.forbidden_constants)|set(last.forbidden_constants)|set(path))
    prefixes=load(HERE/"TARGETS.json")["forbidden_prefixes"]
    for n in path:lean_name(n)
    args="`"+path[0]+" #["+", ".join("`"+n for n in path[1:])+"] "
    body="".join("import "+n+"\n" for n in imports)+"import CandidateAudit\n"
    body+="run_cmd OPICAUnifiedR7.Candidate.runRecompose "+args+" ".join(lean_json(x) for x in
        (plan,provider["constant_table"],denied,prefixes))+" "+("true" if write_members else "false")+"\n"
    return imports,body,denied

def stock(stage,work,body,deadline,module="OpicaAttempt"):
    # No alternate-host exception to the historical production worker contract.
    work.mkdir();src=work/"REQUEST.lean";src.write_text(body,encoding="utf-8")
    from .resource_guard import remaining
    wall=remaining(max(0,min(240,int(deadline-time.monotonic())-300)))
    require(wall>0,"provider replay budget exhausted")
    command=["bash",str(REPO/"verification/opica-round7/isolated_worker.sh"),
             "recompose",str(stage),str(work),str(wall),module]
    require(run(REPO,command,work/"worker-wrapper.log",wall+300)==0,"isolated recomposition stock replay failed")
    receipt=load(work/"STOCK_REPLAY.json");native=receipt["worker"]
    require(receipt["status"]=="STOCK_KERNEL_PASS" and receipt["request_sha256"]==sha(src)
            and native["capability"]=="LINUX_ISOLATED" and native["resource_scope"]["mode"]=="LINUX_CGROUP_V2_TMPFS",
            "recursive stock replay lacks exact isolation/source receipt")
    output=work/"native"
    require((output/(module+".olean")).is_file() and sha(output/(module+".lean"))==sha(src),"recursive stock source/object missing")
    rows=[loads(l.split(b"\t",1)[1]) for l in (output/(module+".lean.log")).read_bytes().splitlines() if l.startswith(b"R7_CANDIDATE\t")]
    require(rows==[receipt["compiler_result"]],"recursive stock compiler receipt differs")
    return rows[0],read_members(output)

def qualify_path(stage,graph,provider,downstream,recipe,work,deadline):
    from .alternate import check_log
    from .checker_environment import configure
    configure(stage,work/"CHECKER_ENVIRONMENT.json")
    path=recipe["path"];plan=recipe["plan"]
    imports,body,denied=source(graph,provider,downstream,plan,path,write_members=True)
    target=TargetSpec.from_dict(downstream["target"])
    overlay=stage/"r7_candidate_comparator";overlay.mkdir(exist_ok=False)
    cfg=stage/"lakefile.toml";original=cfg.read_bytes()
    try:
        names=["CandidateAudit.lean","ComparatorTarget.lean"]
        if target.module=="Calibration":names.append("Calibration.lean")
        for name in names:shutil.copyfile(REPO/"verification/opica-round7"/name,overlay/name)
        libraries=["CandidateAudit","ComparatorTarget","OpicaAttempt","R7Challenge","R7Solution"]
        if target.module=="Calibration":libraries.insert(0,"Calibration")
        with cfg.open("ab") as f:
            for n in libraries:f.write(("\n[[lean_lib]]\nname = \""+n+"\"\nsrcDir = \"r7_candidate_comparator\"\n").encode())
        require(run(stage,["lake","build",*[m for m in imports if local(m) or m=="Calibration" or m.startswith("R7Prop_")],"CandidateAudit","ComparatorTarget"],work/"imports.log",
                    max(1,min(1800,int(deadline-time.monotonic()))))==0,"provider imports failed")
        first,mem=stock(stage,work/"stock-first",body,deadline)
        second,mem2=stock(stage,work/"stock-independent",body,deadline)
        require(first==second and mem==mem2,"fresh provider replays differ")
        require(not mem.intersection(denied),"provider or destination retained through a hidden alias")
        comparison=full_closure(graph,first,downstream,mem)
        write(work/"closure.json",comparison)
        if not comparison["strict_reduction"]:
            return {"status":"PROVED_RECOMPOSITION_NO_COMPRESSION_STOCK_ONLY","closure":comparison,"alternate_kernel":"NOT_REQUIRED_FOR_REJECTED_COMPRESSION"}
        _,alt_body,_=source(graph,provider,downstream,plan,path,write_members=False)
        (overlay/"OpicaAttempt.lean").write_text(alt_body,encoding="utf-8")
        args="`"+lean_name(target.declaration)+" "+lean_string(target.target_kind)
        (overlay/"R7Challenge.lean").write_text("import "+lean_name(target.module)+"\nimport ComparatorTarget\nrun_cmd OPICAUnifiedR7.Comparator.challenge "+args+"\n")
        (overlay/"R7Solution.lean").write_text("import OpicaAttempt\nimport ComparatorTarget\nrun_cmd OPICAUnifiedR7.Comparator.solution "+args+"\n")
        config=overlay/"comparator.json"
        write(config,{"challenge_module":"R7Challenge","solution_module":"R7Solution","theorem_names":["r7_candidate"],
                      "permitted_axioms":sorted(target.allowed_axioms),"enable_nanoda":True})
        require(run(stage,["lake","comparator","--config",str(config.relative_to(stage))],work/"comparator.log",
                    max(1,int(deadline-time.monotonic())))==0,"recursive alternate comparator failed")
        check_log(work/"comparator.log")
        return {"status":"PROVED_RECOMPOSED_COMPRESSED","closure":comparison,"alternate_kernel":"PASS",
                "compiler_receipt_sha256":digest(first),"independent_stock_replay":True}
    finally:
        cfg.write_bytes(original);shutil.rmtree(overlay)
        obj=stage/".lake/build"
        for file in obj.rglob("*") if obj.exists() else ():
            if file.is_file() and file.name.split(".")[0] in {"CandidateAudit","ComparatorTarget","OpicaAttempt","R7Challenge","R7Solution"}:file.unlink()

def run_generations(stage,products,plans,qualified,out):
    out=safe_output(out);verify(products);epoch=load(products/"EPOCH_MANIFEST.json")
    cfg=load(HERE/"SEARCH_BUDGETS.json")
    if epoch.get("scope")=="PRODUCTION_CANARY_ONLY":cfg["provider_max_hops"]=1
    from .resource_guard import remaining
    deadline=time.monotonic()+remaining(cfg["provider_seconds"])
    working=out/"graph.sqlite";shutil.copyfile(products/"graph.sqlite",working);graph=Graph(working,existing=True)
    eligible={}
    for p in plans.values():
        if "frozen" in p and p["frozen"]["target"]["target_kind"]=="type":
            eligible.setdefault(p["frozen"]["target"]["declaration"],[]).append(p)
    forbidden=set(load(HERE/"TARGETS.json")["forbidden_exact"])
    prefixes=load(HERE/"TARGETS.json")["forbidden_prefixes"]
    forbidden|={n for n, in graph.db.execute("SELECT name FROM node") if any(n.startswith(p) for p in prefixes)}
    frontier=[];records=[];seen=set();search_receipts=[]
    try:
        for q in qualified:
            if q.get("alternate_kernel")!="PASS" or q.get("status")!="PROVED_COMPRESSED" or not q.get("accepted_compression"):continue
            p=plans[q["target"]];f=p["frozen"]
            require(q["freeze_sha256"]==digest(f) and q["closure"]["strict_reduction"],"provider qualification mismatch")
            root=f["target"]["declaration"]
            frontier.append({"provider_target":q["target"],"provider_candidate":q["candidate"],"provider_receipt_sha256":digest(q),
                             "plan":q["plan"],"path":[root],"parent":None})
        initial_count=len(frontier);attempted=0;stopping="NO_QUALIFIED_PROVIDERS" if not frontier else "BOUNDED_GENERATIONS"
        for generation in range(1,cfg["provider_generations"]+1):
            nxt=[]
            for parent in frontier:
                routes,receipt=path_routes(graph,parent["path"][-1],eligible,cfg["provider_max_hops"],cfg["provider_max_routes"],forbidden|set(parent["path"][:-1]))
                search_receipts.append({"generation":generation,"parent":digest(parent),**receipt})
                for route,target in [(r,p) for r in routes for p in eligible[r[-1]]]:
                    if attempted>=cfg["provider_max_routes"] or deadline-time.monotonic()<300:
                        stopping="RESOURCE_BUDGET_REACHED";break
                    path=parent["path"]+list(route[1:])
                    if len(path)>7 or len(path)!=len(set(path)):continue
                    key=digest({"provider":parent["provider_candidate"],"provider_target":parent["provider_target"],"path":path,"destination":target["id"],"freeze":target["freeze_sha256"]})
                    if key in seen:continue
                    seen.add(key);attempted+=1
                    recipe={**parent,"path":path,"parent":digest(parent),"generation":generation,"candidate":key,
                            "target":target["id"],"target_freeze_sha256":target["freeze_sha256"],"epoch":epoch}
                    work=out/f"generation-{generation}-{attempted:03d}";work.mkdir();write(work/"recipe.json",recipe)
                    result={**recipe,"status":"UNRESOLVED_RECOMPOSITION","alternate_kernel":"BLOCKED"}
                    try:
                        result.update(qualify_path(stage,graph,plans[parent["provider_target"]]["frozen"],target["frozen"],recipe,work,deadline))
                        if result["status"]=="PROVED_RECOMPOSED_COMPRESSED" and result["alternate_kernel"]=="PASS":
                            nxt.append({**recipe,"qualified_parent_sha256":digest(result)})
                    except (ValueError,OSError,KeyError,subprocess.SubprocessError) as exc:result["reason"]=str(exc)[:1500]
                    records.append(result);write(work/"result.json",result)
                if stopping=="RESOURCE_BUDGET_REACHED":break
            frontier=nxt
            if not frontier or stopping=="RESOURCE_BUDGET_REACHED":break
    finally:graph.db.close();working.unlink()
    if stopping=="BOUNDED_GENERATIONS" and any(r["status"]=="UNRESOLVED_RECOMPOSITION" for r in records):
        stopping="PARTIAL_OR_BLOCKED_GENERATIONS"
    write(out/"RECURSIVE_GENERATIONS.json",{"schema":"OPICA_R7_RECURSIVE_GENERATIONS_V1","epoch":epoch,
          "initial_qualified_providers":initial_count,"attempted":attempted,"records":records,"search_receipts":search_receipts,
          "stopping_reason":stopping,"authority":"EXACT_RECONSTRUCTION_ONLY","new_proposition_provider_overlay":"NOT_IMPLEMENTED_REQUIRES_SEPARATE_TYPE_AND_CLOSURE_TRANSPORT","RH":"OPEN"})
    seal(out)
