"""Same-attempt, exact-freeze work-unit continuation.

Only independently revalidated sealed candidate receipts may be restored.
Partial or malformed candidates are never treated as completed work.
No prior-attempt or archived compiled object is installed into the fresh stage.
"""
from pathlib import Path
import shutil
from .policy import OPEN
from .dispositions_v2 import NEGATIVE
from .evidence_v2 import verify_candidate
from ..opica_round7_unified_compression.common import load,require,digest,sha,write
from ..opica_round7_unified_compression.transport import verify,seal

RESOLVED={"QUALIFIED_EXACT_PROPOSITION",*NEGATIVE}
class CheckpointInterrupted(Exception):
    """Intentional interruption in the real compiler canary only."""

def identity_for(plan,schedule,provider_context):
    f=plan["frozen"]
    return {"schema":"OPICA_MSM_CHECKPOINT_V1","epoch":f["epoch"],
            "freeze_sha256":plan["freeze_sha256"],"plan_sha256":digest(plan),
            "schedule_sha256":digest(schedule),"provider_context_sha256":digest(provider_context),
            "claims":OPEN}

def begin(work,plan,schedule,context):
    row=identity_for(plan,schedule,context)
    write(work/"CHECKPOINT_PLAN.json",row)
    return row

def validate(previous,expected):
    previous=Path(previous).resolve()
    require(previous.is_dir() and load(previous/"CHECKPOINT_PLAN.json")==expected,
            "MSM checkpoint source, attempt, freeze or provider context differs")
    if (previous/"TRANSPORT_MANIFEST.json").is_file():verify(previous)
    return previous

def recover(previous,work,index,candidate,plan,graph,reference=None,providers=()):
    label=f"attempt-{index:03d}";src=previous/label
    if not (src/"TRANSPORT_MANIFEST.json").is_file():return None
    require(src.is_dir() and not src.is_symlink(),"invalid checkpoint candidate directory")
    verify(src);q=load(src/"QUALIFICATION.json")
    require(q["candidate"]==candidate and q["freeze_sha256"]==plan["freeze_sha256"],
            "checkpoint candidate identity differs")
    if q["status"] not in RESOLVED:return None
    a={"candidate":candidate,"status":q["status"],"receipt_sha256":digest(q),"path":label}
    require(verify_candidate(previous,a,plan,graph,reference,providers)==q,"checkpoint raw evidence differs")
    dest=work/label;require(not dest.exists(),"checkpoint output already present")
    # Retain exact proof evidence, not objects for import. The only fresh
    # provider construction, when requested, runs the normal stock materializer.
    shutil.copytree(src,dest);verify(dest)
    require(sha(dest/"TRANSPORT_MANIFEST.json")==sha(src/"TRANSPORT_MANIFEST.json"),"restored evidence differs")
    return q,{"candidate":candidate["id"],"path":label,
              "transport_sha256":sha(dest/"TRANSPORT_MANIFEST.json"),
              "qualification_sha256":digest(q),"producer_epoch":plan["frozen"]["epoch"],
              "authority":"SAME_ATTEMPT_INDEPENDENT_RAW_EVIDENCE_RECONCILED"}

def verify_recovered(folder,row,plan,schedule):
    expected=identity_for(plan,schedule,row["provider_context"])
    require(load(folder/"CHECKPOINT_PLAN.json")==expected,"checkpoint plan receipt differs")
    recovered=row.get("recovered_candidates",[]);seen=set()
    by={a["candidate"]["id"]:a for a in row["attempts"]}
    for r in recovered:
        k=r["candidate"];require(k in by and k not in seen,"unexpected recovered candidate");seen.add(k)
        a=by[k];require(a["status"] in RESOLVED and r["path"]==a["path"]
                 and r["transport_sha256"]==sha(folder/a["path"]/"TRANSPORT_MANIFEST.json")
                 and r["qualification_sha256"]==a["receipt_sha256"]
                 and r["producer_epoch"]==expected["epoch"]
                 and r["authority"]=="SAME_ATTEMPT_INDEPENDENT_RAW_EVIDENCE_RECONCILED","recovered candidate evidence differs")
