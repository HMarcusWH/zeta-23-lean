"""Cross-attempt candidate recovery with original archive and independently checked bytes.

Only provider-free exact semantic menus may reuse old completed proof/negative
receipts. New named providers are always materialized freshly. Other work is
recomputed, never treated as completed. Measurements are never recovered.
"""
from __future__ import annotations
import argparse, copy, os, shutil, subprocess, zipfile
from pathlib import Path
from .policy import OPEN
from .checkpoint_v4 import identity_for,RESOLVED
from .dispositions_v2 import qualification_schedule
from .execution import source
from ..opica_round7_unified_compression.common import identity,load,loads,require,sha,digest,write,safe_output,MAX_ROW
from ..opica_round7_unified_compression.checkpoint_transport import api,REPO_SLUG
from ..opica_round7_unified_compression.receipt_intake import safe_zip
from ..opica_round7_unified_compression.transport import verify,seal,manifest

def stable_epoch(e):
    require(all(k in e for k in ("head","tree","compiler","package_lock_sha256","effective_source_digest","definition_sha256","policy_sha256","run","attempt","msm_scope")),"incomplete checkpoint epoch")
    return {k:v for k,v in e.items() if k not in {"attempt","stage_receipt_sha256"}}

def semantic(f):
    g=copy.deepcopy(f);g["epoch"]=stable_epoch(g["epoch"])
    g["target"]["allowed_constants"]=sorted(g["target"]["allowed_constants"].values())
    g["constant_table"]=sorted(({k:v for k,v in x.items() if k!="id"} for x in g["constant_table"]),key=lambda x:(x["declaration"],x["module"],x["role"]))
    return g

def compatible(old,new):
    a=old["frozen"];b=new["frozen"]
    return (a["epoch"]["run"]==b["epoch"]["run"] and
            int(a["epoch"]["attempt"])<int(b["epoch"]["attempt"]) and
            not a["prerequisite_receipts"] and not b["prerequisite_receipts"] and
            semantic(a)==semantic(b) and old["status"]==new["status"]=="FROZEN")

def artifact_metadata(a):
    producer=api(f"actions/runs/{a['run']}/attempts/{a['producer_attempt']}")
    row=api(f"actions/artifacts/{a['artifact_id']}")
    require(row["id"]==a["artifact_id"] and row["name"]==a["artifact_name"]
            and row["digest"]=="sha256:"+a["archive_sha256"]
            and row["workflow_run"]["id"]==int(a["run"])
            and row["workflow_run"]["head_sha"]==producer["head_sha"]==a["head"]
            and producer["run_attempt"]==int(a["producer_attempt"]),
            "MSM checkpoint artifact origin differs")

def fetch(out,lane):
    out=safe_output(out);e=identity();rid=os.environ["GITHUB_RUN_ID"];attempt=int(os.environ["GITHUB_RUN_ATTEMPT"])
    require(lane in {"support","supplier","historical","calibration","composition"},"unreviewed MSM checkpoint lane")
    a={"schema":"OPICA_MSM_PRIOR_ATTEMPT_V1",**e,"run":rid,"consumer_attempt":str(attempt),"lane":lane,"status":"NO_PRIOR_ARTIFACT","claims":OPEN}
    if attempt>1:
        raw=[]
        for page in range(1,21):
            rs=api(f"actions/runs/{rid}/artifacts?per_page=100&page={page}")["artifacts"];raw.extend(rs)
            if len(rs)<100:break
        prefix="round7-msm-composition" if lane=="composition" else "round7-msm-lanes-"+lane
        for old in range(attempt-1,0,-1):
            name=f"{prefix}-{rid}-{old}"
            found=[x for x in raw if x["name"]==name and not x["expired"]]
            if not found:continue
            require(len(found)==1,"ambiguous previous MSM checkpoint")
            row=found[0];a.update({"artifact_id":row["id"],"artifact_name":name,"producer_attempt":str(old),
                "archive_sha256":row["digest"].removeprefix("sha256:")})
            require(len(a["archive_sha256"])==64,"prior MSM archive digest missing")
            artifact_metadata(a)
            with (out/"producer.zip").open("xb") as f:
                subprocess.run(["gh","api",f"repos/{REPO_SLUG}/actions/artifacts/{row['id']}/zip"],stdout=f,check=True,timeout=900)
            require(sha(out/"producer.zip")==a["archive_sha256"],"prior MSM ZIP differs")
            safe_zip(out/"producer.zip",out/"payload")
            a.update({"status":"AUTHENTICATED_PRIOR_ATTEMPT","payload_manifest_sha256":digest(manifest(out/"payload"))})
            break
    write(out/"PRIOR_ATTEMPT_AUTHORIZATION.json",a)

def bind_prior(payload,out,e,which):
    if payload is None:return None
    payload=payload.resolve();a=load(payload.parent/"PRIOR_ATTEMPT_AUTHORIZATION.json")
    require(a["schema"]=="OPICA_MSM_PRIOR_ATTEMPT_V1" and a["status"]=="AUTHENTICATED_PRIOR_ATTEMPT"
            and all(a[k]==e[k] for k in ("head","tree","run")) and a["consumer_attempt"]==e["attempt"]
            and int(a["producer_attempt"])<int(e["attempt"]) and a["lane"]==which and a["claims"]==OPEN,
            "MSM prior lane identity differs")
    require(sha(payload.parent/"producer.zip")==a["archive_sha256"] and digest(manifest(payload))==a["payload_manifest_sha256"],
            "MSM prior lane bytes differ")
    artifact_metadata(a)
    shutil.copyfile(payload.parent/"producer.zip",out/"PRIOR_ATTEMPT.zip")
    write(out/"PRIOR_ATTEMPT_AUTHORIZATION.json",a)
    return payload

def prior_plan(previous,plan):
    old=load(previous/"FROZEN_PLAN.json")
    require(digest(old["frozen"])==old["freeze_sha256"] and digest(plan["frozen"])==plan["freeze_sha256"],"prior freeze digest differs")
    schedule=qualification_schedule(old)
    require(load(previous/"QUALIFICATION_SCHEDULE.json")==schedule
            and load(previous/"CHECKPOINT_PLAN.json")==identity_for(old,schedule,[]),"prior frozen checkpoint schedule differs")
    require(compatible(old,plan),"prior candidate menu is not semantically comparable")
    return old,schedule

def recover(previous,work,index,candidate,plan,graph,reference,providers):
    if providers or previous is None:return None
    from .evidence_v2 import verify_candidate
    try:old,schedule=prior_plan(previous,plan)
    except (ValueError,OSError,KeyError,TypeError):return None
    body=source(plan["frozen"],candidate,[])
    for j,c in enumerate(schedule["scheduled"]):
        if source(old["frozen"],c,[])!=body:continue
        label=f"attempt-{j:03d}";src=previous/label
        if not (src/"TRANSPORT_MANIFEST.json").is_file():continue
        try:
            verify(src);q=load(src/"QUALIFICATION.json")
            if q["status"] not in RESOLVED or "prior_attempt_origin" in q:continue
            a={"path":label,"candidate":c,"status":q["status"],"receipt_sha256":digest(q)}
            require(verify_candidate(previous,a,old,graph,reference,[])==q,"prior candidate replay differs")
        except (ValueError,OSError,KeyError,TypeError,RuntimeError):continue
        dest=work/f"attempt-{index:03d}"
        require(not dest.exists(),"current checkpoint destination exists")
        try:
            shutil.copytree(src,dest)
            (dest/"TRANSPORT_MANIFEST.json").unlink();(dest/"QUALIFICATION.json").unlink()
            origin={"producer_epoch":old["frozen"]["epoch"],"prior_label":label,"prior_candidate":c,
                    "prior_qualification_sha256":digest(q),"prior_freeze_sha256":old["freeze_sha256"],
                    "prior_transport_sha256":sha(src/"TRANSPORT_MANIFEST.json"),
                    "authority":"REVALIDATED_PRIOR_ATTEMPT_RAW_EVIDENCE_NOT_NEW_EXECUTION"}
            current={**q,"candidate":candidate,"freeze_sha256":plan["freeze_sha256"],"prior_attempt_origin":origin}
            write(dest/"QUALIFICATION.json",current);seal(dest)
            a={"path":dest.name,"candidate":candidate,"status":current["status"],"receipt_sha256":digest(current)}
            require(verify_candidate(work,a,plan,graph,reference,[])==current,"current candidate replay differs")
            return current
        except (ValueError,OSError,KeyError,TypeError,RuntimeError):
            if dest.exists():shutil.rmtree(dest)
    return None

def verify_origin(folder,a,plan,q,providers):
    origin=q.get("prior_attempt_origin")
    if origin is None:return
    require(not providers,"provider-bound proof cannot reuse prior attempt evidence")
    lane=folder.parent.parent
    auth=load(lane/"PRIOR_ATTEMPT_AUTHORIZATION.json");e=plan["frozen"]["epoch"];old_e=origin["producer_epoch"]
    require(auth["schema"]=="OPICA_MSM_PRIOR_ATTEMPT_V1" and auth["status"]=="AUTHENTICATED_PRIOR_ATTEMPT"
            and auth["claims"]==OPEN and all(auth[k]==e[k] for k in ("head","tree","run"))
            and auth["consumer_attempt"]==e["attempt"] and auth["producer_attempt"]==old_e["attempt"],
            "prior candidate authorization differs")
    archive=lane/"PRIOR_ATTEMPT.zip";require(sha(archive)==auth["archive_sha256"],"prior candidate archive bytes differ")
    artifact_metadata(auth)
    prefix="targets/"+plan["id"]+"/";label=origin["prior_label"]
    require(label.startswith("attempt-") and label[8:].isdigit() and len(label)==11,"invalid prior candidate label")
    with zipfile.ZipFile(archive) as z:
        def read(name):
            matches=[x for x in z.infolist() if x.filename==name]
            require(len(matches)==1 and matches[0].file_size<=MAX_ROW,"prior archived member missing or oversize")
            return z.read(matches[0])
        old=loads(read(prefix+"FROZEN_PLAN.json"));schedule=qualification_schedule(old)
        require(old["frozen"]["epoch"]==old_e and digest(old["frozen"])==old["freeze_sha256"]==origin["prior_freeze_sha256"]
                and compatible(old,plan) and loads(read(prefix+"QUALIFICATION_SCHEDULE.json"))==schedule
                and loads(read(prefix+"CHECKPOINT_PLAN.json"))==identity_for(old,schedule,[]),"prior frozen menu replay differs")
        j=int(label[8:]);require(j<len(schedule["scheduled"]) and schedule["scheduled"][j]==origin["prior_candidate"],"prior candidate schedule differs")
        old_q=loads(read(prefix+label+"/QUALIFICATION.json"))
        raw=read(prefix+label+"/TRANSPORT_MANIFEST.json")
        import hashlib
        require(hashlib.sha256(raw).hexdigest()==origin["prior_transport_sha256"] and digest(old_q)==origin["prior_qualification_sha256"]
                and old_q["status"] in RESOLVED and "prior_attempt_origin" not in old_q and old_q["candidate"]==origin["prior_candidate"]
                and old_q["freeze_sha256"]==old["freeze_sha256"],"prior qualification authority differs")
        require(source(old["frozen"],old_q["candidate"],[])==source(plan["frozen"],a["candidate"],[]),"prior and current proof source differs")
        require(q=={**old_q,"candidate":a["candidate"],"freeze_sha256":plan["freeze_sha256"],"prior_attempt_origin":origin},"prior qualification was altered")
        old_files=loads(raw)["files"];new_files=manifest(folder/a["path"])
        require({k:v for k,v in old_files.items() if k!="QUALIFICATION.json"}=={k:v for k,v in new_files.items() if k!="QUALIFICATION.json"},
                "prior recovered raw evidence differs")

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("out",type=Path);p.add_argument("lane");x=p.parse_args();fetch(x.out,x.lane)
