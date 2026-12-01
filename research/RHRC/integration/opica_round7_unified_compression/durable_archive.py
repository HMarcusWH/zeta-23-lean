"""Content-addressed archival of actual run artifacts, with independent readback.

The operator supplies a separately provisioned persistent store. A local
temporary directory or upload wrapper is not a durability guarantee.
No original external source acquisition is performed.
"""
from __future__ import annotations
import argparse
import hashlib
import os
from pathlib import Path,PurePosixPath
import re
import shutil
import stat
import subprocess
import tempfile
import zipfile
from .receipt_catalog_v2 import effective_catalog
from .common import HERE,REPO,identity,load,loads,require,sha,digest,write,safe_output
from .transport import verify
from .legacy_harvest import pages,api,REPOSITORY
from .scope_contract import policy

MAX_MEMBERS=200000
MAX_EXPANDED=512*1024**3

def zip_inventory(path):
    result={};total=0
    with zipfile.ZipFile(path) as z:
        members=z.infolist()
        require(0<len(members)<=MAX_MEMBERS,"archive member denominator invalid")
        seen=set()
        for m in members:
            n=m.filename.rstrip("/")
            parts=PurePosixPath(n).parts
            require(n and not n.startswith("/") and "\\" not in n and all(x not in {"",".",".."} for x in n.split("/"))
                    and PurePosixPath(n).as_posix()==n and n not in seen and len(n)<=2048
                    and all(len(x)<=255 for x in parts),"unsafe or duplicate archive member")
            seen.add(n)
            mode=(m.external_attr>>16)&0xffff
            require(not stat.S_ISLNK(mode) and stat.S_IFMT(mode) in {0,stat.S_IFREG,stat.S_IFDIR},"unsafe archive object")
            if m.is_dir():continue
            total+=m.file_size;require(total<=MAX_EXPANDED,"archive expansion resource guard")
            with z.open(m) as f:h=hashlib.file_digest(f,"sha256").hexdigest()
            result[n]={"bytes":m.file_size,"sha256":h}
    require(result,"empty evidence archive")
    return result

def path_for(store,h):
    require(isinstance(h,str) and re.fullmatch(r"[a-f0-9]{64}",h),"invalid object digest")
    return store/"sha256"/(h+".zip")

def store_root(store):
    require(store.is_dir() and not store.is_symlink(),"persistent store must be separately provisioned")
    store=store.resolve()
    require(not store.is_relative_to(REPO),"research archive must not pollute proof checkout")
    d=store/"sha256";d.mkdir(exist_ok=True)
    require(d.is_dir() and not d.is_symlink(),"invalid content-addressed store")
    return store

def object_record(store,path,h):
    require(path.is_file() and not path.is_symlink() and sha(path)==h,"archive object digest differs")
    inv=zip_inventory(path)
    return {"sha256":h,"bytes":path.stat().st_size,"object":path.relative_to(store).as_posix(),
            "member_count":len(inv),"member_inventory_sha256":digest(inv),"members":inv}

def retain_artifact(store,spec):
    """Reuse only independently checked byte-identical objects; no overwrite."""
    a=api(f"repos/{REPOSITORY}/actions/artifacts/{spec['id']}")
    require(a["id"]==spec["id"] and a["workflow_run"]["id"]==spec["run"]
            and a["workflow_run"]["head_sha"]==spec["head"],"artifact source identity differs")
    h=a["digest"].removeprefix("sha256:")
    require(a["digest"]=="sha256:"+h and re.fullmatch(r"[a-f0-9]{64}",h),"artifact digest missing")
    if spec.get("sha256"):require(h==spec["sha256"],"pinned historical digest differs")
    target=path_for(store,h)
    if not target.is_file():
        require(not a["expired"],"artifact expired before durable preservation")
        fd,raw=tempfile.mkstemp(prefix=".incoming-",dir=target.parent);os.close(fd);tmp=Path(raw)
        try:
            with tmp.open("wb") as stream:
                subprocess.run(["gh","api",f"repos/{REPOSITORY}/actions/artifacts/{a['id']}/zip"],
                               stdout=stream,check=True,timeout=3600)
            require(sha(tmp)==h,"downloaded artifact bytes differ")
            try:os.link(tmp,target)
            except FileExistsError:pass
        finally:tmp.unlink(missing_ok=True)
    record=object_record(store,target,h)
    return {"artifact":a["id"],"name":a["name"],"run":spec["run"],"head":spec["head"],
            "attempt_scope":spec.get("attempt_scope","HISTORICAL_PINNED"),"origin":spec["origin"],**record}

def retain_directory(store,folder,label):
    verify(folder)
    fd,raw=tempfile.mkstemp(prefix=".incoming-",dir=store/"sha256");os.close(fd);tmp=Path(raw)
    try:
        # Fixed member metadata; stream large files, never load the graph into RAM.
        with zipfile.ZipFile(tmp,"w",compression=zipfile.ZIP_DEFLATED,allowZip64=True) as z:
            for file in sorted(folder.rglob("*")):
                require(not file.is_symlink(),"linked durable evidence refused")
                if not file.is_file():continue
                info=zipfile.ZipInfo(file.relative_to(folder).as_posix(),date_time=(1980,1,1,0,0,0))
                info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
                with file.open("rb") as a,z.open(info,"w",force_zip64=True) as b:shutil.copyfileobj(a,b,1<<20)
        h=sha(tmp);target=path_for(store,h)
        try:os.link(tmp,target)
        except FileExistsError:pass
        return {"artifact":None,"name":label,"origin":"SEALED_OPERATOR_INPUT",**object_record(store,target,h)}
    finally:tmp.unlink(missing_ok=True)

def required_names(run,attempt):
    suffix=f"-{run}-{attempt}"
    targets=[x["id"] for x in load(HERE/"TARGETS.json")["targets"]]
    early=load(HERE/"SEARCH_BUDGETS.json")["frontier_targets"]
    names={"round7-contracts","round7-launch-authorization","round7-history","round7-discovery",
           "round7-global-freeze","round7-early-discovery","round7-early-global-freeze",
           "round7-early-compiler-frontier","round7-general-generations","round7-morning"}
    names|={"round7-lane-"+x for x in ("roots","propositions","0","1","2","3")}
    names|={"round7-host-"+str(i) for i in range(2)}|{"round7-host-preimport-"+str(i) for i in range(2)}
    names|={"round7-alternate-"+str(i) for i in range(6)}|{"round7-early-qualified-"+str(i) for i in range(6)}
    names|={prefix+t for t in targets for prefix in ("round7-capsule-","round7-execution-","round7-worker-build-")}
    names|={prefix+t for t in early for prefix in ("round7-early-capsule-","round7-early-execution-","round7-early-worker-build-")}
    if (HERE.parent/"opica_round7_minimum_sufficient/PROFILE.json").is_file():
        names|={"round7-msm-contracts","round7-msm-launch-authorization","round7-msm-intake","round7-msm-graph",
                "round7-msm-discovery","round7-msm-composition","round7-msm-exchange","round7-msm-harvest","round7-msm-combined"}
        names|={"round7-msm-definition-"+str(i) for i in range(2)}
        names|={"round7-msm-lanes-"+x for x in ("support","supplier","historical","calibration")}
        names|={"round7-msm-ablation-"+str(i) for i in range(30)}
        names|={"round7-msm-benchmark-"+str(i) for i in range(12)}
    return {n+suffix for n in names}

def artifact_inventory(run):
    return pages(f"repos/{REPOSITORY}/actions/runs/{run}/artifacts","artifacts")

def run_attempt(run,attempt,head):
    r=api(f"repos/{REPOSITORY}/actions/runs/{run}/attempts/{attempt}")
    require(r["id"]==int(run) and r["run_attempt"]==int(attempt) and r["head_sha"]==head,
            "workflow run/attempt identity differs")
    return r

def exact_attempt_artifacts(run,attempt,head,origin):
    suffix=f"-{run}-{attempt}"
    rows=[a for a in artifact_inventory(run) if a["name"].endswith(suffix)]
    require(len({a["name"] for a in rows})==len(rows),"ambiguous same-attempt artifact names")
    return [{"id":a["id"],"run":int(run),"head":head,"origin":origin,"attempt_scope":str(attempt),
             "sha256":a.get("digest","").removeprefix("sha256:")} for a in sorted(rows,key=lambda a:a["name"])]

def member(record,name):
    matches=[n for n in record["members"] if n==name or n.endswith("/"+name)]
    require(len(matches)==1,"missing or ambiguous evidence member: "+name)
    return matches[0],record["members"][matches[0]]

def read_small(store,record,name):
    n,m=member(record,name);require(m["bytes"]<=4*1024*1024,"oversized receipt")
    with zipfile.ZipFile(store/record["object"]) as z:raw=z.read(n)
    require(hashlib.sha256(raw).hexdigest()==m["sha256"],"receipt bytes differ")
    return loads(raw)

def collect(run,attempt,store,store_id,morning,harvest,out):
    ident=identity();store=store_root(store);out=safe_output(out)
    require(isinstance(store_id,str) and len(store_id.strip())>=8,"operator storage identity required")
    verify(morning);verify(harvest)
    execution=load(morning/"CAMPAIGN_ACCEPTANCE.json");epoch=execution["epoch"]
    require({k:epoch[k] for k in ident}==ident and str(epoch["run"])==str(run) and str(epoch["attempt"])==str(attempt),
            "morning evidence source/run/attempt differs")
    legacy=load(harvest/"LEGACY_WORKFLOW_HARVEST.json");require(legacy["identity"]==ident,"final harvest source differs")
    launch=run_attempt(run,attempt,ident["head"])
    require(launch["event"]=="push" and launch["head_branch"]=="run/opica-r7-"+ident["head"]
            and launch["status"]=="completed","not a completed exact launch")
    rows=[];errors=[];seen=set()
    def retain(spec):
        if spec["id"] in seen:return
        seen.add(spec["id"])
        try:rows.append(retain_artifact(store,spec))
        except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError,zipfile.BadZipFile) as exc:
            errors.append({"artifact":spec["id"],"origin":spec["origin"],"reason":str(exc)[:1500]})
    for spec in exact_attempt_artifacts(run,attempt,ident["head"],"CAMPAIGN"):
        retain(spec)
    campaign={r["name"]:r for r in rows if r["origin"]=="CAMPAIGN"}
    missing=sorted(required_names(run,attempt)-campaign.keys())
    try:
        a=campaign[f"round7-launch-authorization-{run}-{attempt}"]
        authorization=read_small(store,a,"LAUNCH_AUTHORIZATION.json")
        require(authorization["schema"]=="OPICA_R10_LAUNCH_AUTHORIZATION_V1"
                and authorization["canonical"]["status"]=="PASS_EXACT_HEAD_CANONICAL_FRESHNESS"
                and authorization["canonical"]["identity"]==ident
                and authorization["status"]=="PASS" and authorization["head"]==ident["head"] and authorization["tree"]==ident["tree"]
                and str(authorization["run"])==str(run) and str(authorization["attempt"])==str(attempt),"launch authorization differs")
        pre=int(authorization["canary_run"]);pa=int(authorization["canary_attempt"])
        pr=run_attempt(pre,pa,ident["head"])
        require(pr["status"]=="completed" and pr["conclusion"]=="success","preflight run incomplete")
        for spec in exact_attempt_artifacts(pre,pa,ident["head"],"EXACT_PREFLIGHT"):
            retain(spec)
        gate=next(r for r in rows if r["origin"]=="EXACT_PREFLIGHT" and r["name"]==f"round7-canary-gate-{pre}-{pa}")
        require(digest(read_small(store,gate,"CANARY_GATE.json"))==authorization["canary_gate_sha256"],"preflight gate differs")
    except (ValueError,OSError,KeyError,TypeError,StopIteration,subprocess.SubprocessError) as exc:errors.append({"stage":"preflight-archive","reason":str(exc)[:1500]})
    for spec in effective_catalog()["artifacts"]:
        retain({**spec,"origin":"PINNED_HISTORICAL","attempt_scope":str(spec["attempt"])})
    # Preserve exact-head legacy artifacts as historical data. An artifact name
    # without attempt identity is not silently rebound to the latest attempt.
    optional=set(policy()["optional_workflows"])
    run_inventory={}
    for r in legacy["runs"]:
        if r["id"]==int(run) or (r.get("path") or "").split("@",1)[0] in optional:continue
        run_inventory.setdefault(r["id"],set()).add(r["run_attempt"])
    for rid,attempts in sorted(run_inventory.items()):
        try:
            for a in artifact_inventory(rid):
                matched=[n for n in sorted(attempts) if a["name"].endswith(f"-{rid}-{n}")]
                retain({"id":a["id"],"run":rid,"head":ident["head"],"origin":"LEGACY_EXACT_HEAD",
                        "attempt_scope":str(matched[0]) if len(matched)==1 else "ATTEMPT_REQUIRES_REVIEW"})
        except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError) as exc:errors.append({"run":rid,"reason":str(exc)[:1200]})
    try:
        m=campaign[f"round7-morning-{run}-{attempt}"]
        for n in ("TRANSPORT_MANIFEST.json","ROUND7_ACCEPTANCE.json","FINAL_REVIEW_REQUIREMENTS.json","CAMPAIGN_ACCEPTANCE.json"):
            # Multi-directory upload uses a r7-morning prefix.
            key="r7-morning/"+n if "r7-morning/"+n in m["members"] else n
            require(m["members"][key]["sha256"]==sha(morning/n),"local morning differs from hosted artifact: "+n)
    except (ValueError,KeyError,OSError) as exc:errors.append({"stage":"morning-binding","reason":str(exc)[:1200]})
    rows.append(retain_directory(store,harvest,"final-workflow-harvest"))
    publication={"schema":"OPICA_R10_DURABLE_PUBLICATION_V1","epoch":epoch,"store_id":store_id,
        "campaign_run":int(run),"campaign_attempt":int(attempt),"campaign_conclusion":launch["conclusion"],
        "morning_manifest_sha256":sha(morning/"TRANSPORT_MANIFEST.json"),
        "final_harvest_manifest_sha256":sha(harvest/"TRANSPORT_MANIFEST.json"),
        "objects":sorted(rows,key=lambda r:(r["origin"],r["name"],str(r["artifact"]))),
        "missing_required_artifacts":missing,"errors":errors,
        "complete":not missing and not errors and legacy["collection_complete"] and launch["conclusion"]=="success",
        "authority":"BYTE_PUBLICATION_ONLY_REQUIRES_INDEPENDENT_READBACK_AND_RETENTION_REVIEW","RH":"OPEN"}
    write(out/"DURABLE_PUBLICATION.json",publication)
    return publication

def validate_complete_inventory(r,store):
    """Derive coverage from archived identities instead of a green boolean."""
    require(not r["missing_required_artifacts"] and not r["errors"] and r["campaign_conclusion"]=="success",
            "durable campaign inventory incomplete")
    run,attempt=r["campaign_run"],r["campaign_attempt"];epoch=r["epoch"]
    ident={k:epoch[k] for k in ("head","tree")}
    require(str(epoch["run"])==str(run) and str(epoch["attempt"])==str(attempt),"durable campaign epoch differs")
    campaign=[x for x in r["objects"] if x["origin"]=="CAMPAIGN"]
    require(len({x["name"] for x in campaign})==len(campaign)
            and all(x["head"]==ident["head"] and x["run"]==run and x["attempt_scope"]==str(attempt) for x in campaign),
            "durable campaign object identity differs")
    by={x["name"]:x for x in campaign}
    require(required_names(run,attempt)<=by.keys(),"durable campaign denominator differs")
    historical=[x for x in r["objects"] if x["origin"]=="PINNED_HISTORICAL"]
    wanted={x["id"]:(x["run"],x["head"],str(x["attempt"]),x["sha256"]) for x in effective_catalog()["artifacts"]}
    require(len(historical)==len(wanted) and
            {x["artifact"]:(x["run"],x["head"],x["attempt_scope"],x["sha256"]) for x in historical}==wanted,
            "historical durable pin denominator differs")
    authorization=read_small(store,by[f"round7-launch-authorization-{run}-{attempt}"],"LAUNCH_AUTHORIZATION.json")
    require(authorization["schema"]=="OPICA_R10_LAUNCH_AUTHORIZATION_V1" and authorization["status"]=="PASS"
            and all(authorization[k]==v for k,v in ident.items())
            and str(authorization["run"])==str(run) and str(authorization["attempt"])==str(attempt),
            "durable launch receipt differs")
    pre,pa=authorization["canary_run"],authorization["canary_attempt"]
    preflight=[x for x in r["objects"] if x["origin"]=="EXACT_PREFLIGHT"]
    require(all(x["head"]==ident["head"] and x["run"]==pre and x["attempt_scope"]==str(pa) for x in preflight),
            "durable preflight source differs")
    preby={x["name"]:x for x in preflight}
    from .gate_receipts import NAMES
    names={"round7-contracts","round7-preflight","round7-archive-canary","round7-pipeline-canary","round7-canary-gate"}
    names|={"round7-canary-receipt-"+n for n in NAMES}
    names|={"round7-target-preflight-"+n.removeprefix("target-") for n in NAMES if n.startswith("target-")}
    require(len(preby)==len(preflight) and {f"{n}-{pre}-{pa}" for n in names}<=preby.keys(),"durable preflight denominator differs")
    gate=read_small(store,preby[f"round7-canary-gate-{pre}-{pa}"],"CANARY_GATE.json")
    require(digest(gate)==authorization["canary_gate_sha256"] and gate["status"]=="PASS",
            "durable preflight gate differs")
    canonical=authorization["canonical"]
    require(canonical["identity"]==ident and canonical["status"]=="PASS_EXACT_HEAD_CANONICAL_FRESHNESS","durable canonical binding differs")
    matches=[x for x in r["objects"] if x["artifact"]==canonical["producer"]["artifact"]]
    require(len(matches)==1 and matches[0]["sha256"]==canonical["producer"]["archive_sha256"],
            "canonical producer missing from durable archive")
    m=by[f"round7-morning-{run}-{attempt}"]
    n="r7-morning/TRANSPORT_MANIFEST.json" if "r7-morning/TRANSPORT_MANIFEST.json" in m["members"] else "TRANSPORT_MANIFEST.json"
    require(m["members"][n]["sha256"]==r["morning_manifest_sha256"],"durable morning manifest differs")
    final=[x for x in r["objects"] if x["origin"]=="SEALED_OPERATOR_INPUT" and x["name"]=="final-workflow-harvest"]
    require(len(final)==1 and final[0]["members"]["TRANSPORT_MANIFEST.json"]["sha256"]==r["final_harvest_manifest_sha256"],
            "durable final workflow harvest manifest differs")
    return True

def readback(publication,store,store_id,out=None):
    r=load(publication)
    require(r["schema"]=="OPICA_R10_DURABLE_PUBLICATION_V1" and r["store_id"]==store_id and r["RH"]=="OPEN","durable publication identity differs")
    store=store_root(store)
    require(len({(x["origin"],x["name"],x["artifact"]) for x in r["objects"]})==len(r["objects"]),"duplicate archived identity")
    checked=[]
    for row in r["objects"]:
        obj=path_for(store,row["sha256"])
        x=object_record(store,obj,row["sha256"])
        require(all(row[k]==v for k,v in x.items()),"durable retrieved object or member inventory differs")
        checked.append({"sha256":row["sha256"],"member_inventory_sha256":x["member_inventory_sha256"]})
    if r["complete"]:validate_complete_inventory(r,store)
    receipt={"schema":"OPICA_R10_DURABLE_READBACK_V1","epoch":r["epoch"],"store_id":store_id,
             "publication_sha256":sha(publication),"checked_objects":checked,
             "status":"PASS_ALL_RETAINED_BYTES" if r["complete"] else "PARTIAL_PUBLICATION_BYTES_VERIFIED",
             "authority":"ACTUAL_READBACK_NOT_RETENTION_ATTESTATION","RH":"OPEN"}
    if out is not None:write(out,receipt)
    return receipt

if __name__=="__main__":
    a=argparse.ArgumentParser();sub=a.add_subparsers(dest="mode",required=True)
    c=sub.add_parser("collect");c.add_argument("run",type=int);c.add_argument("attempt",type=int)
    for n in ("store","morning","harvest","out"):c.add_argument(n,type=Path)
    c.add_argument("--store-id",required=True)
    b=sub.add_parser("readback")
    for n in ("publication","store","out"):b.add_argument(n,type=Path)
    b.add_argument("--store-id",required=True)
    x=a.parse_args()
    if x.mode=="collect":collect(x.run,x.attempt,x.store,x.store_id,x.morning,x.harvest,x.out)
    else:readback(x.publication,x.store,x.store_id,x.out)
