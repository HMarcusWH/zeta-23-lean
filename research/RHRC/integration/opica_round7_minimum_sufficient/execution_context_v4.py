"""Exact provider availability and conditional research accounting.

A missing supplier is not a mathematical impossibility. A conditional lane
is not an executed search. Only the independent DAG consumer may reconcile
it, and only from completed, authenticated parent dispositions.
"""
from .policy import OPEN,read,targets,target_by_id
from .dispositions_v2 import complete_search,summarize
from ..opica_round7_unified_compression.common import digest,require

CONDITIONAL="CONDITIONAL_PREREQUISITE_NOT_AVAILABLE"

def provider_context(providers):
    declarations=[r["declaration"] for r in providers]
    require(len(declarations)==len(set(declarations)),"duplicate provider declaration")
    return sorted([{"declaration":p["declaration"],"target":p["target"],
                    "generation":p["generation"],"receipt_sha256":p["receipt_sha256"],
                    "record_sha256":digest(p)} for p in providers],
                  key=lambda p:p["declaration"])

def admit_wave(prior,new):
    """Check atomic generation visibility; independent callers must replay proof bytes too."""
    provider_context(prior)
    by={p["declaration"]:p for p in prior};after=max([p["generation"] for p in prior]+[0])+1
    seen=set()
    for p in new:
        require(p["declaration"] not in by and p["declaration"] not in seen and
                type(p["generation"]) is int and p["generation"]==after and
                p["status"]=="QUALIFIED_MATERIALIZED" and p["parents"]==sorted(set(p["parents"])) and
                set(p["parents"])<=by.keys() and all(by[x]["generation"]<after for x in p["parents"]),
                "provider wave identity, generation or ancestry differs")
        seen.add(p["declaration"])
    return provider_context([*prior,*new])

def missing_prerequisites(target,providers):
    required=set(target.get("prerequisites",[]))
    seen=[p["target"] for p in providers if p["target"] in required]
    require(len(seen)==len(set(seen)),"ambiguous prerequisite provider")
    return sorted(required-set(seen))

def conditional_record(target,providers):
    missing=missing_prerequisites(target,providers)
    require(missing,"conditional branch has all prerequisites")
    context=provider_context(providers)
    return {"schema":"OPICA_MSM_CONDITIONAL_EXECUTION_V1","target":target["id"],
            "required":sorted(target.get("prerequisites",[])),"missing":missing,
            "provider_context_sha256":digest(context),
            "disposition":"NOT_EXECUTED_REQUIRES_INDEPENDENT_PARENT_RECONCILIATION","claims":OPEN}

def verify_context(row,target,providers):
    context=provider_context(providers)
    require(row["target"]==target and row["id"]==target["id"]
            and row["provider_context"]==context
            and row["provider_context_sha256"]==digest(context),"target provider context differs")
    if row["status"]==CONDITIONAL:
        require(row.get("conditional")==conditional_record(target,providers)
                and not row.get("attempts") and not row.get("provider")
                and not row.get("qualified") and not row.get("qualification_schedule")
                and row.get("execution_disposition")=="CONDITIONAL_NOT_EXECUTED",
                "conditional row contains execution or proof authority")
    return True

def reconcile_conditions(rows,expected):
    """Call only after raw target/provider evidence was independently verified."""
    result={};pending=set(rows)
    require(pending<=expected.keys(),"unknown target in execution accounting")
    while pending:
        ready=sorted(k for k in pending if set(expected[k].get("prerequisites",[]))<=result.keys())
        if not ready:
            for k in sorted(pending):result[k]={"status":"INCOMPLETE_PARENT_OR_CYCLE","missing":[]}
            break
        for k in ready:
            row=rows[k];target=expected[k]
            require(row["target"]==target,"conditional target policy differs")
            if row["status"]==CONDITIONAL:
                missing=row["conditional"]["missing"]
                require(missing==sorted(set(missing)) and missing
                        and set(missing)<=set(target.get("prerequisites",[])),"conditional missing parent set differs")
                # A completed negative search or a recursively justified conditional
                # is the only acceptable absence of a mandatory supplier.
                ok=all(result[p]["status"] in {"COMPLETE_NO_MATCH","COMPLETE_NEGATIVE","CONDITIONAL_RECONCILED"}
                       for p in missing)
                status="CONDITIONAL_RECONCILED" if ok else "INCOMPLETE_PREREQUISITE"
            else:
                status=summarize(row);missing=[]
            result[k]={"status":status,"missing":missing}
            pending.remove(k)
    return result

def accounted(row):
    return row["status"] in {"COMPLETE_QUALIFIED","COMPLETE_NEGATIVE","COMPLETE_NO_MATCH","CONDITIONAL_RECONCILED"}

def lane_targets(which):
    ts=targets()
    if which=="support":return [t for t in ts if t["id"] in read("TARGETS.json")["mandatory_s1"][:4]]
    if which=="supplier":return [target_by_id("s1-independent-supplier")]
    if which=="composition":return [target_by_id("s1-composed-rh")]
    if which=="historical":return [t for t in ts if t["generic"]]
    if which=="calibration":return [target_by_id("calibration-existing-supplier")]
    raise ValueError("unreviewed MSM research lane")
