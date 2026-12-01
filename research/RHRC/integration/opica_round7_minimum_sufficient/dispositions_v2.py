"""Separate bounded execution from mathematical outcomes; no generic failure is negative evidence."""
from .policy import OPEN
from ..opica_round7_unified_compression.common import load,require,sha,digest
from ..opica_composition.executor import native_resource_failure,_lean_error_messages

NEGATIVE=("REJECTED_SCOPED_APPLICATION","REJECTED_ARITHMETIC_OVER_CAP")
QUALIFIED="QUALIFIED_EXACT_PROPOSITION"
RESOLVED={QUALIFIED,*NEGATIVE}
MARKERS=("TYPE_REJECTED_THIS_APPLICATION:","R7 forbidden transitive dependency",
         "R7 hidden unconditional RH dependency","R7 forbidden axiom","R7 forbidden structural axiom")

def scoped_rejection(work,body):
    """Derive a rejection from the exact trusted worker source/log, never exception text."""
    try:
        r=load(work/"STOCK_REPLAY.json")
        native=r["worker"]; folder=work/"native"; request=work/"REQUEST.lean"
        if not (request.read_bytes()==body.encode("utf-8")
                and r["request_sha256"]==sha(request)
                and (folder/"OpicaAttempt.lean").read_bytes()==request.read_bytes()
                and r["status"]=="BLOCKED_RECOMPOSITION"
                and native["capability"]=="LINUX_ISOLATED"
                and native["resource_scope"]["mode"]=="LINUX_CGROUP_V2_TMPFS"
                and native["exit_code"]!=0 and not native["resource_status"]
                and not native_resource_failure(native)):
            return None
        log=folder/"OpicaAttempt.lean.log"
        messages=_lean_error_messages(log.read_text(encoding="utf-8",errors="replace"),folder,"OpicaAttempt.lean")
        if not messages or not all(any(x.startswith(p) for p in MARKERS) for x in messages):
            return None
        return {"diagnostic_sha256":digest(messages),"log_sha256":sha(log),
                "stock_sha256":sha(work/"STOCK_REPLAY.json"),"request_sha256":sha(request)}
    except (ValueError,OSError,KeyError,TypeError):
        return None

def qualification_schedule(plan):
    """Freeze scheduled work before kernel execution; logical omissions are not timeouts.

    The reviewed qualification cap is distinct from the retrieval candidate cap.
    The raw retrieval-completeness flag is retained, never silently promoted.
    """
    from .policy import read
    f=plan["frozen"];cfg=read("SEARCH_BUDGETS.json")
    candidates=[];support=f.get("support_script")
    if support and set(support["prerequisites"])<=set(f["prerequisite_receipts"]):
        candidates.append({"kind":"reviewed-support","id":digest({"script":support["sha256"],"parents":f["prerequisite_receipts"]})})
    candidates.extend({"kind":"restricted","id":r["action_id"],"plan":r["term_plan"]} for r in plan.get("candidates",[]))
    require(len({x["id"] for x in candidates})==len(candidates),"duplicate qualification candidate")
    cap=cfg["ablation_candidates"] if f.get("ablation") else cfg["maximum_qualification_per_target"]
    require(type(cap) is int and cap>0,"invalid qualification cap")
    return {"schema":"OPICA_MSM_QUALIFICATION_SCHEDULE_V1","freeze_sha256":plan["freeze_sha256"],
            "retrieval_sha256":digest(plan),"cap":cap,"retrieved":len(candidates),
            "scheduled":candidates[:cap],"not_scheduled":[x["id"] for x in candidates[cap:]],
            "not_scheduled_reason":"FROZEN_QUALIFICATION_CAP","claims":OPEN}

def summarize(row):
    """A complete frozen selected menu may be negative; never upgrade a timeout."""
    attempts=row.get("attempts",[])
    ids=[a.get("candidate",{}).get("id") for a in attempts]
    expected=row.get("planned_candidates")
    if type(expected) is not int or expected<0 or expected!=len(attempts) or len(set(ids))!=len(ids) or any(not x for x in ids):
        return "BLOCKED_OR_INCOMPLETE"
    schedule=row.get("qualification_schedule")
    if schedule is not None:
        scheduled=schedule.get("scheduled",[])
        omitted=schedule.get("not_scheduled",[])
        if (schedule.get("schema")!="OPICA_MSM_QUALIFICATION_SCHEDULE_V1"
                or schedule.get("claims")!=OPEN or schedule.get("freeze_sha256")!=row.get("freeze_sha256")
                or type(schedule.get("cap")) is not int or len(scheduled)>schedule["cap"]
                or schedule.get("retrieved")!=len(scheduled)+len(omitted)
                or len(scheduled)!=expected or ids!=[x["id"] for x in scheduled]
                or [a["candidate"] for a in attempts]!=scheduled
                or len(set(omitted))!=len(omitted) or set(ids)&set(omitted)):
            return "BLOCKED_OR_INCOMPLETE"
    if row.get("missing_prerequisites") or row.get("fatal_materialization"):
        return "BLOCKED_OR_INCOMPLETE"
    if row.get("status") not in {QUALIFIED,"NO_MATCH_BOUNDED","OPEN_NO_QUALIFIED_PROOF","NO_QUALIFIED_PROOF_BOUNDED"}:
        return "BLOCKED_OR_INCOMPLETE"
    if not row.get("bounded_menu_complete") or any(a.get("status") not in RESOLVED for a in attempts):
        return "PARTIAL_BUDGET_OR_UNRESOLVED"
    if not attempts:
        return "COMPLETE_NO_MATCH" if row["status"]=="NO_MATCH_BOUNDED" else "BLOCKED_OR_INCOMPLETE"
    if any(a["status"]==QUALIFIED for a in attempts):
        return "COMPLETE_QUALIFIED" if row["status"]==QUALIFIED else "BLOCKED_OR_INCOMPLETE"
    return "COMPLETE_NEGATIVE" if row["status"] in {"OPEN_NO_QUALIFIED_PROOF","NO_QUALIFIED_PROOF_BOUNDED"} else "BLOCKED_OR_INCOMPLETE"

def complete_search(row):
    return summarize(row) in {"COMPLETE_NO_MATCH","COMPLETE_QUALIFIED","COMPLETE_NEGATIVE"}
