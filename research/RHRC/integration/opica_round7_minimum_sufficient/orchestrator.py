"""Independent MSM lanes within the same governed Round 7 execution."""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import time
from .policy import OPEN,read,targets,target_by_id,policy_digest
from .compiler import epoch as stage_epoch,overlay,export,check_graph,source_files,run
from .freeze import menu,propose
from .execution import choices,qualify,materialize,source,audit
from .dispositions_v2 import summarize,NEGATIVE,qualification_schedule
from .execution_context_v4 import provider_context,missing_prerequisites,conditional_record,CONDITIONAL,lane_targets,admit_wave
from . import checkpoint_v4
from ..opica_round7_unified_compression.common import identity,load,require,digest,sha,write,safe_output
from ..opica_round7_unified_compression.transport import verify,seal,graph_fingerprint
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.qualification_audit import stock_receipt
from ..opica_round7_unified_compression.alternate import check_log
from ..opica_round7_unified_compression.resource_guard import remaining

def proof_ref(path):
    verify(path)
    return load(path/"QUALIFICATION.json")

def independent_plan(graph,epoch,target,providers,work,cell=None,reference=None,restricted_modules=None,retrieval_adapter=None):
    f=menu(graph,epoch,target,providers,cell,reference,restricted_modules)
    if f["status"]!="FROZEN":return f
    copy=work/"independent-menu.sqlite"
    graph.db.commit();shutil.copyfile(Path(graph.db.execute("PRAGMA database_list").fetchone()[2]),copy)
    other=Graph(copy,existing=True)
    try:
        g=menu(other,epoch,target,providers,cell,reference,restricted_modules)
        require(f==g,"independent MSM menu differs")
        if retrieval_adapter is None:
            a=propose(f,graph,epoch["msm_scope"]);b=propose(g,other,epoch["msm_scope"])
        else:
            a=retrieval_adapter(f,graph,work/"historical-producer");b=retrieval_adapter(g,other,work/"historical-independent")
        if a!=b:
            write(work/"DISCOVERY_REPLAY_BLOCKER.json",{"producer":a,"independent":b,
                  "status":"BLOCKED_OPERATIONAL_OR_RETRIEVAL_MISMATCH","claims":OPEN})
            return {**f,"status":"BLOCKED_INDEPENDENT_RETRIEVAL"}
        return {**a,"independent_replay_sha256":digest(b)}
    finally:other.db.close();copy.unlink()

def execute_target(stage,graph,epoch,target,providers,work,deadline,*,cell=None,reference=None,
                   restricted_modules=None,materialize_result=False,overlay_path=None,generation=1,retrieval_adapter=None,resume_from=None,interrupt_after=None):
    require(interrupt_after is None or epoch["msm_scope"]=="canary" and type(interrupt_after)is int and interrupt_after>0,"unreviewed checkpoint interrupt")
    work.mkdir();context=provider_context(providers)
    r={"id":target["id"],"scope":epoch["msm_scope"],"target":target,"status":"BLOCKED","claims":OPEN,
       "provider_context":context,"provider_context_sha256":digest(context)}
    if missing_prerequisites(target,providers):
        r.update({"status":CONDITIONAL,"conditional":conditional_record(target,providers),
                  "execution_disposition":"CONDITIONAL_NOT_EXECUTED"})
        write(work/"TARGET_RESULT.json",r);seal(work);return r
    chosen=None
    try:
        require(deadline-time.monotonic()>300,"resource deadline before target")
        p=independent_plan(graph,epoch,target,providers,work,cell,reference,restricted_modules,retrieval_adapter)
        write(work/"FROZEN_PLAN.json",p)
        if p["status"]!="FROZEN":
            r["status"]=p["status"]
            if cell:r["cell"]=cell
        else:
            schedule=qualification_schedule(p)
            all_candidates=choices(p,providers)
            require(all_candidates[:schedule["cap"]]==schedule["scheduled"] and
                    [x["id"] for x in all_candidates[schedule["cap"]:]]==schedule["not_scheduled"],
                    "qualification schedule differs from frozen candidates")
            write(work/"QUALIFICATION_SCHEDULE.json",schedule)
            checkpoint=checkpoint_v4.begin(work,p,schedule,context)
            previous=None;prior=None
            if resume_from is not None:
                old=load(resume_from/"CHECKPOINT_PLAN.json")
                if old["epoch"]==checkpoint["epoch"]:previous=checkpoint_v4.validate(resume_from,checkpoint)
                elif not providers:prior=resume_from
            c=schedule["scheduled"];attempted=[];recovered=[]
            for i,x in enumerate(c):
                if deadline-time.monotonic()<300:
                    attempted.append({"candidate":x,"status":"DEFERRED_CONFIGURED_BUDGET"});continue
                restored=checkpoint_v4.recover(previous,work,i,x,p,graph,reference,providers) if previous is not None else None
                if restored is not None:
                    q,receipt=restored;recovered.append(receipt)
                else:
                    from .checkpoint_v8 import recover as recover_prior
                    q=recover_prior(prior,work,i,x,p,graph,reference,providers) if prior is not None else None
                    if q is None:q=qualify(stage,graph,p,x,providers,work/f"attempt-{i:03d}",deadline,reference)
                if interrupt_after==i+1:raise checkpoint_v4.CheckpointInterrupted("intentional canary interruption after sealed candidate")
                attempted.append({"candidate":x,"status":q["status"],"receipt_sha256":digest(q),"path":f"attempt-{i:03d}"})
                if q["status"]=="QUALIFIED_EXACT_PROPOSITION" and chosen is None:
                    chosen=(x,q,f"attempt-{i:03d}")
            r.update({"attempts":attempted,"recovered_candidates":recovered,"planned_candidates":len(c),"qualification_schedule":schedule,
                      "retrieved_candidates":schedule["retrieved"],"bounded_menu_complete":p["bounded_menu_complete"],
                      "freeze_sha256":p["freeze_sha256"],"retrieval":p["provenance"],
                      "missing_prerequisites":sorted(set(target.get("prerequisites",[]))-{x["target"] for x in providers})})
            if chosen:
                x,q,path=chosen
                r.update({"status":"QUALIFIED_EXACT_PROPOSITION","qualified":q,"selected_candidate":x,"qualification_path":path})
                if materialize_result:
                    provider=materialize(stage,overlay_path,graph,p,x,q,providers,work/"provider",deadline,generation,
                                         narrow=target["id"]=="s1-conditional-closure")
                    r["provider"]=provider
            elif r["missing_prerequisites"]:r["status"]="BLOCKED_PREREQUISITE"
            elif not c and p["bounded_menu_complete"]:r["status"]="NO_MATCH_BOUNDED"
            elif not c:r["status"]="RESOURCE_EXHAUSTED_OR_PARTIAL_RETRIEVAL"
            elif p["bounded_menu_complete"] and len(attempted)==len(c) and all(a["status"] in NEGATIVE for a in attempted):
                r["status"]="NO_QUALIFIED_PROOF_BOUNDED"
            else:r["status"]="OPEN_NO_QUALIFIED_PROOF"
            if target["id"]=="s1-independent-supplier" and not chosen:r["supplier"]="OPEN_SUPPLIER"
            if target.get("calibration"):r["authority"]="CALIBRATION_ONLY_NO_DONOR"
    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:
        r["status"]="BLOCKED_TARGET_EXECUTION";r["reason"]=str(exc)[:1500]
        if (work/"provider").is_dir():r["fatal_materialization"]=True
    r["execution_disposition"]=summarize(r)
    write(work/"TARGET_RESULT.json",r);seal(work)
    return r

def restore_provider(stage,graph,overlay_path,archive,row,providers,work,deadline):
    verify(archive);p=load(archive/"FROZEN_PLAN.json");q=proof_ref(archive/row["qualification_path"])
    require(q==row["qualified"] and q["candidate"]==row["selected_candidate"] and
            q["status"]=="QUALIFIED_EXACT_PROPOSITION" and q["alternate_kernel"]=="PASS","archived proof not qualified")
    f=p["frozen"];require(digest(f)==p["freeze_sha256"]==q["freeze_sha256"] and f["policy_sha256"]==policy_digest(),
                           "archived exact target differs")
    e=f["epoch"];require({k:e[k] for k in identity()}==identity(),"archived provider source differs")
    x=row["selected_candidate"];body=source(f,x,providers)
    first,mem=stock_receipt(archive/row["qualification_path"]/"producer",body)
    for name in ("independent","fresh-stock"):
        a,m=stock_receipt(archive/row["qualification_path"]/name,body)
        require(a==first and m==mem,"archived raw independent proof differs")
    require(digest(first)==q["compiler_result_sha256"] and audit(graph,first,mem,f)==q["closure"],"archived closure identity differs")
    check_log(archive/row["qualification_path"]/"comparator.log")
    require(sha(archive/row["qualification_path"]/"comparator.log")==q["alternate_log_sha256"],"archived alternate log differs")
    old=row["provider"]
    got=materialize(stage,overlay_path,graph,p,x,q,providers,work,deadline,old["generation"],
                    narrow=row["id"]=="s1-conditional-closure")
    require(got==old,"fresh reconstructed provider identity differs")
    return got

def load_providers(stage,graph,overlay_path,archives,out,deadline,epoch):
    candidates=[]
    for a in archives:
        verify(a);r=load(a/"MSM_LANE.json")
        require(r["epoch"]==epoch,"provider lane epoch differs")
        for t in r["records"]:
            if t.get("provider"):candidates.append((a,t))
    result=[];pending=list(candidates);out.mkdir()
    while pending:
        available={r["target"] for r in result}
        available_decls={r["declaration"] for r in result}
        ready=[(a,r) for a,r in pending if set(r["target"].get("prerequisites",[]))<=available and set(r["provider"]["parents"])<=available_decls]
        require(ready,"provider prerequisite cycle or missing source")
        for a,r in sorted(ready,key=lambda v:(v[1]["provider"]["generation"],v[1]["id"])):
            require(r["id"] not in available,"duplicate imported provider target")
            archive=a/"targets"/r["id"]
            require(load(archive/"TARGET_RESULT.json")==r,"provider wrapper differs")
            result.append(restore_provider(stage,graph,overlay_path,archive,r,result,out/r["id"],deadline))
            pending.remove((a,r))
    return result

def lane(stage,result,shared,out,which,archives=(),resume_from=None):
    e=check_graph(shared);actual=stage_epoch(stage,result,"research")
    for k in ("head","tree","compiler","package_lock_sha256","effective_source_digest","run","attempt","definition_sha256"):
        require(e[k]==actual[k],"MSM lane stage differs: "+k)
    out=safe_output(out);deadline=time.monotonic()+remaining(17400)
    if resume_from is not None and (resume_from.parent/"PRIOR_ATTEMPT_AUTHORIZATION.json").is_file():
        from .checkpoint_v8 import bind_prior
        resume_from=bind_prior(resume_from,out,e,which)
    working=out/"working.sqlite";shutil.copyfile(shared/"graph.sqlite",working)
    graph=Graph(working,existing=True);records=[];providers=[]
    try:
        with overlay(stage,"research",result) as ov:
            require(run(stage,["lake","build",*sorted(source_files("research"))],out/"definitions-build.log",15000)==0,
                    "MSM lane definitions failed")
            if archives:providers=load_providers(stage,graph,ov,archives,out/"imported-providers",deadline,e)
            wanted=lane_targets(which)
            (out/"targets").mkdir()
            for t in wanted:
                mat=which in {"support","supplier","historical"} and not t.get("calibration") and (not t.get("terminal_candidate") or t["id"]=="s1-conditional-closure")
                row=execute_target(stage,graph,e,t,providers,out/"targets"/t["id"],deadline,
                    materialize_result=mat,overlay_path=ov,generation=max([r["generation"] for r in providers]+[0])+1,
                    resume_from=(resume_from/"targets"/t["id"]) if resume_from is not None and (resume_from/"targets"/t["id"]/"CHECKPOINT_PLAN.json").is_file() else None)
                records.append(row)
                if row.get("provider"):providers.append(row["provider"])
                if row.get("fatal_materialization"):break
            observed={r["id"] for r in records}
            for t in wanted:
                if t["id"] not in observed:records.append({"id":t["id"],"status":"BLOCKED_PRIOR_MATERIALIZATION","target":t,"claims":OPEN})
    finally:graph.db.close();working.unlink(missing_ok=True)
    write(out/"MSM_LANE.json",{"schema":"OPICA_MSM_LANE_V1","epoch":e,"lane":which,"records":records,
          "providers":[r for r in providers if r["target"] in {t["id"] for t in records}],
          "status":"EVIDENCE_RETAINED_NOT_PROJECT_ADMISSION","claims":OPEN})
    seal(out)

def canary(stage,result,out):
    from ..opica_round7_unified_compression.recursive_provider import stock
    from ..opica_round7_unified_compression.research_controller import lean_json
    from ..opica_round7_unified_compression.graph_capsule import make_projection
    out=safe_output(out);e=stage_epoch(stage,result,"canary")
    records=[];providers=[]
    with overlay(stage,"canary",result) as ov:
        # Cold compiler preparation must not spend the qualification reserve.
        reserve=os.environ.get("R7_JOB_RESERVE_SECONDS")
        os.environ["R7_JOB_RESERVE_SECONDS"]=str(int(reserve or "900")+6900)
        try:export(stage,"canary",out/"definitions",e)
        finally:
            if reserve is None:os.environ.pop("R7_JOB_RESERVE_SECONDS",None)
            else:os.environ["R7_JOB_RESERVE_SECONDS"]=reserve
        require(remaining(6600)>=6600,"MSM canary qualification reserve unavailable after compiler preparation")
        deadline=time.monotonic()+remaining(6600)
        gpath=out/"working.sqlite";shutil.copyfile(out/"definitions/extension.sqlite",gpath)
        graph=Graph(gpath,existing=True);(out/"targets").mkdir()
        try:
            recovered_canary=False
            for t in targets("canary"):
                previous=None
                if not recovered_canary:
                    previous=out/"interrupted-target"
                    try:execute_target(stage,graph,e,t,providers,previous,deadline,interrupt_after=1)
                    except checkpoint_v4.CheckpointInterrupted:pass
                    else:raise ValueError("actual candidate checkpoint interruption not exercised")
                    require(not (previous/"TARGET_RESULT.json").exists(),"interrupted candidate completed target unexpectedly")
                row=execute_target(stage,graph,e,t,providers,out/"targets"/t["id"],deadline,resume_from=previous,
                                   materialize_result=not t["terminal_candidate"],overlay_path=ov,generation=len(providers)+1)
                records.append(row)
                if previous is not None:
                    require(len(row.get("recovered_candidates",[]))==1,"real interrupted candidate was not recovered")
                    recovered_canary=True
                require(row["status"]=="QUALIFIED_EXACT_PROPOSITION","real MSM implication/supplier/composition canary failed")
                if row.get("provider"):
                    admit_wave(providers,[row["provider"]]);providers.append(row["provider"])
            bad=out/"forbidden-control"
            body="import R7MSM_Controls\nimport MSMNamedAudit\n"
            body+="theorem OpicaAttempt.result : ∃ d : ℕ, d=0 := OPICAMSM.Controls.supplier\n"
            body+="run_cmd OPICAMSM.NamedAudit.checkNamedExisting "+chr(96)+"OpicaAttempt.result "+chr(96)+"OPICAMSM.Canary.supplier \"value\" "+lean_json([])+" "+lean_json(["OPICAMSM.Controls."])+" true\n"
            rejected=False
            try:stock(stage,bad,body,deadline)
            except (ValueError,OSError,subprocess.SubprocessError):
                log=bad/"native/OpicaAttempt.lean.log"
                rejected=log.is_file() and "R7 forbidden transitive dependency" in log.read_text(encoding="utf-8",errors="replace")
            require(rejected,"actual compiler forbidden dependency control not rejected")
            r=records[-1];folder=out/"targets"/r["id"];p=load(folder/"FROZEN_PLAN.json");f=p["frozen"]
            body=source(f,r["selected_candidate"],providers)
            proof,mem=stock_receipt(folder/r["qualification_path"]/"producer",body)
            members=mem-{"OpicaAttempt.result"};seeds={n for channel in ("type_refs","value_refs","structural_refs") for n in proof[channel]}
            typed=set(f["target"]["allowed_constants"].values());props={f["target"]["declaration"]}
            require(graph.closure_many(seeds)==members,"canary exact compiler membership differs")
            projected=out/"canary-capsule.sqlite"
            fp=make_projection(graph,projected,(seeds,members,typed,props))
            cap=Graph(projected,existing=True)
            try:
                require(graph_fingerprint(cap)==fp and audit(cap,proof,mem,f)==audit(graph,proof,mem,f),
                        "canary capsule closure differs")
            finally:cap.db.close()
            write(out/"MSM_CANARY.json",{"schema":"OPICA_MSM_CANARY_V1","epoch":e,"records":records,
                  "actual_forbidden_rejection":True,"capsule_equal":True,"provider_count":len(providers),
                  "same_attempt_candidate_resume":recovered_canary,
                  "status":"PASS_REAL_MSM_CANARY_ONLY","claims":OPEN})
        finally:graph.db.close();gpath.unlink(missing_ok=True)
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser();sub=a.add_subparsers(dest="mode",required=True)
    c=sub.add_parser("canary")
    for n in ("stage","result","out"):c.add_argument(n,type=Path)
    l=sub.add_parser("lane")
    for n in ("stage","result","shared","out"):l.add_argument(n,type=Path)
    l.add_argument("which",choices=["support","supplier","composition","historical","calibration"])
    l.add_argument("--archives",type=Path);l.add_argument("--resume",type=Path)
    x=a.parse_args()
    if x.mode=="canary":canary(x.stage,x.result,x.out)
    else:lane(x.stage,x.result,x.shared,x.out,x.which,
              sorted(p for p in x.archives.iterdir() if (p/"MSM_LANE.json").is_file()) if x.archives else [],x.resume)
