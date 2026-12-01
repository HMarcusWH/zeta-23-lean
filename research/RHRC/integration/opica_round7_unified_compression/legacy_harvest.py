"""Inventory exact-head legacy workflow jobs without promoting green wrappers."""
from __future__ import annotations
import argparse
import subprocess
import os
import time
import shutil
from pathlib import Path
from .common import HERE, identity, load, loads, require, safe_output, write, sha, digest
from .transport import seal,verify

REPOSITORY="HMarcusWH/zeta-23-lean"
def api(endpoint):
    return loads(subprocess.check_output(["gh","api",endpoint],timeout=90))
def pages(endpoint,key):
    items=[]
    for page in range(1,21):
        raw=api(endpoint+("&" if "?" in endpoint else "?")+f"per_page=100&page={page}")
        part=raw[key];items.extend(part)
        if len(part)<100:return items
    raise ValueError("GitHub evidence pagination bound exceeded")

def classify(workflow,job):
    from .scope_contract import policy
    path=(workflow.get("path") or "").split("@",1)[0]
    name=(job.get("name") or "").lower()
    if path in policy()["optional_workflows"]:
        return "OPTIONAL_HISTORICAL"
    if any(x in name for x in ("contract","source scope","source lock","canonical","artifact","transport","canary-summary","launch","resource","checker-preflight","preflight")):
        return "INFRASTRUCTURE"
    if any(x in name for x in ("lean","kernel","axiom","independent","compiler","proof validity","formal verification")):
        return "FORMAL_VALIDITY"
    if "round7-unified-compression" in path and any(x in name for x in ("discovery","search","provider","harvest")):
        return "RESEARCH_PRODUCING"
    if "post" in path or "opica" in path:
        return "REGRESSION"
    # Unknown job purpose requires reviewer classification. Metadata alone is not evidence.
    return "REQUIRES_CLASSIFICATION"

def job_key(row):
    return (row["run"],row["attempt"],row["job"])

def capture_logs(out,runs,ident,resume=None,seconds=900):
    """Bound each collection slice, not the campaign's total denominator."""
    from .resource_guard import remaining,disk_reason
    deadline=time.monotonic()+remaining(seconds)
    records=[];previous={};resume_error=None
    if resume:
        try:
            verify(resume)
            old=load(resume/"LEGACY_WORKFLOW_HARVEST.json")
            require(old["identity"]==ident,"prior harvest source differs")
            for r in old["actual_job_logs"]:
                k=job_key(r);require(k not in previous,"duplicate prior job receipt")
                previous[k]=r
        except (ValueError,OSError,KeyError,TypeError) as exc:
            resume_error=str(exc)[:1000];previous={}
    for r in runs:
        for job in r.get("jobs",[]):
            row={"run":r["id"],"attempt":r["run_attempt"],"job":job["id"],"workflow":r["name"],
                 "workflow_path":r.get("path"),"job_name":job["name"],"job_status":job["status"],
                 "conclusion":job["conclusion"],"head":r["head_sha"],"tree":ident["tree"],
                 "classification":classify(r,job),"authority":"RAW_LOG_NOT_SCIENTIFIC_VERDICT"}
            file=out/"job-logs"/f"{r['id']}-{r['run_attempt']}-{job['id']}.log"
            prior=previous.get(job_key(row))
            # Reuse only a completed exact-identity byte-verified log. Pending and failed
            # collection slices are retried; a new attempt never inherits old conclusions.
            if prior and prior.get("status")=="CAPTURED" and all(prior.get(k)==v for k,v in row.items()):
                try:
                    rel=Path(prior["file"])
                    require(rel.as_posix()==file.relative_to(out).as_posix() and not rel.is_absolute(),
                            "prior job log path differs")
                    raw=resume/rel
                    require(raw.is_file() and not raw.is_symlink() and sha(raw)==prior["sha256"]
                            and raw.stat().st_size==prior["bytes"],"prior job log bytes differ")
                    file.parent.mkdir(exist_ok=True)
                    shutil.copyfile(raw,file)
                    records.append({**row,"status":"CAPTURED","file":rel.as_posix(),"sha256":sha(file),
                                    "bytes":file.stat().st_size,"reused_exact_prior_harvest":True})
                    continue
                except (ValueError,OSError,KeyError,TypeError) as exc:
                    file.unlink(missing_ok=True)
                    row["resume_rejection"]=str(exc)[:500]
            if job["status"]!="completed":
                records.append({**row,"status":"PENDING_JOB_NOT_COMPLETE"});continue
            if job["conclusion"]=="skipped":
                records.append({**row,"status":"SKIPPED_EXPLICIT_NOT_PASS"});continue
            if time.monotonic()+30>=deadline or disk_reason(out):
                records.append({**row,"status":"NOT_RUN_LOG_RESOURCE_BUDGET"});continue
            file.parent.mkdir(exist_ok=True)
            try:
                with file.open("xb") as stream:
                    result=subprocess.run(["prlimit","--fsize=134217728","--","gh","api",
                                           f"repos/{REPOSITORY}/actions/jobs/{job['id']}/logs"],
                        stdout=stream,stderr=subprocess.PIPE,timeout=min(120,max(1,int(deadline-time.monotonic()))))
                row.update({"status":"CAPTURED" if result.returncode==0 and file.stat().st_size else "PARTIAL_OR_BLOCKED_LOG",
                            "file":file.relative_to(out).as_posix(),"sha256":sha(file),"bytes":file.stat().st_size})
            except (OSError,subprocess.SubprocessError) as exc:
                row.update({"status":"BLOCKED_LOG","reason":str(exc)[:500]})
                if file.is_file():row.update({"file":file.relative_to(out).as_posix(),"sha256":sha(file),"bytes":file.stat().st_size})
            records.append(row)
    require(len({job_key(r) for r in records})==len(records),"duplicate exact-head job inventory")
    return records,resume_error

def inventory(ident):
    runs=[];errors=[]
    try:
        found=pages(f"repos/{REPOSITORY}/actions/runs?head_sha={ident['head']}","workflow_runs")
        for raw in sorted(found,key=lambda x:x["id"]):
            if raw["head_sha"]!=ident["head"] or raw["event"] not in {"pull_request","push","workflow_dispatch"}:continue
            for attempt in range(1,int(raw["run_attempt"])+1):
                record={k:raw.get(k) for k in ("id","name","path","event","head_sha","head_branch","run_attempt","status","conclusion","html_url")}
                record["run_attempt"]=attempt
                record["latest_attempt"]=int(raw["run_attempt"])
                try:
                    a=raw if attempt==raw["run_attempt"] else api(f"repos/{REPOSITORY}/actions/runs/{raw['id']}/attempts/{attempt}")
                    require(a["id"]==raw["id"] and a["head_sha"]==ident["head"] and a["run_attempt"]==attempt,
                            "historical attempt identity differs")
                    record.update({k:a.get(k) for k in ("status","conclusion","html_url")})
                    jobs=pages(f"repos/{REPOSITORY}/actions/runs/{raw['id']}/attempts/{attempt}/jobs","jobs")
                    record["jobs"]=[{k:j.get(k) for k in ("id","name","status","conclusion","steps","html_url")} for j in jobs]
                    record["job_inventory"]="OBSERVED"
                except (ValueError,KeyError,subprocess.SubprocessError) as exc:
                    record["job_inventory"]="UNAVAILABLE";record["error"]=str(exc)[:1000]
                record["authority"]="WORKFLOW_METADATA_ONLY_REQUIRES_SCIENTIFIC_HARVEST"
                runs.append(record)
    except (ValueError,KeyError,subprocess.SubprocessError) as exc:
        errors.append(str(exc)[:1800])
    return runs,errors

def capture(out,ident,resume=None,compare=None,seconds=900):
    runs,errors=inventory(ident)
    records,resume_error=capture_logs(out,runs,ident,resume,seconds)
    if resume_error:errors.append("RESUME_REJECTED: "+resume_error)
    comparison=[]
    if compare:
        try:
            verify(compare);old=load(compare/"LEGACY_WORKFLOW_HARVEST.json")
            previous={}
            for r in old["actual_job_logs"]:
                previous.setdefault((r.get("workflow_path"),r["job_name"]),[]).append(
                    {k:r.get(k) for k in ("head","run","attempt","job","conclusion","status","sha256")})
            for r in records:
                comparison.append({"key":list(job_key(r)),"previous":previous.get((r["workflow_path"],r["job_name"]),[]),
                                   "current":{k:r.get(k) for k in ("conclusion","status","sha256")},
                                   "authority":"METADATA_AND_BYTE_COMPARISON_REQUIRES_MATHEMATICAL_INTERPRETATION"})
        except (ValueError,OSError,KeyError,TypeError) as exc:errors.append("COMPARISON_REJECTED: "+str(exc)[:1000])
    incomplete=[list(job_key(r)) for r in records if r["classification"]!="OPTIONAL_HISTORICAL" and r["status"] not in {"CAPTURED","SKIPPED_EXPLICIT_NOT_PASS"}]
    complete=bool(runs) and not errors and all(r.get("job_inventory")=="OBSERVED" and r["status"]=="completed" for r in runs if classify(r,{"name":""})!="OPTIONAL_HISTORICAL") and not incomplete
    receipt={"schema":"OPICA_R10_WORKFLOW_HARVEST_V1","identity":ident,"runs":runs,"errors":errors,
             "historical_regression_contract":load(HERE/"historical_regressions.json"),"actual_job_logs":records,
             "job_denominator":len(records),"incomplete_job_keys":incomplete,"collection_complete":complete,
             "previous_comparison":comparison,"scientific_dispositions":"REQUIRES_INDEPENDENT_REVIEW","RH":"OPEN"}
    write(out/"LEGACY_WORKFLOW_HARVEST.json",receipt)
    return receipt

def harvest(out,host,resume=None,compare=None,seconds=900):
    out=safe_output(out);ident=identity();receipt=capture(out,ident,resume,compare,seconds);errors=[]
    host_rows=[]
    for folder in sorted(host.iterdir()) if host.is_dir() else []:
        if not (folder/"HOST_COVERAGE.json").is_file():continue
        try:
            verify(folder);row=load(folder/"HOST_COVERAGE.json")
            require({k:row["epoch"][k] for k in ident}==ident,"host epoch source mismatch")
            inv=load(folder/"SOURCE_INVENTORY.json")
            require(row["epoch"].get("run")==os.environ.get("GITHUB_RUN_ID") and row["epoch"].get("attempt")==os.environ.get("GITHUB_RUN_ATTEMPT"),"host receipt attempt mismatch")
            expected=load(HERE/"PREIMPORT_BASELINE.json") if row["epoch"]["id"]=="preimport-host" else ident
            require(row["epoch"]["source_head"]==expected["head"] and row["epoch"]["source_tree"]==expected["tree"],
                    "historical host baseline identity differs")
            require(row["epoch"]["id"] in {"historical-host","preimport-host"} and row["groups"]==2 and row["lane"] in {0,1},
                    "historical host partition identity differs")
            require(not set(inv["selected"])&set(inv["other_partitions"]) and
                    len(inv["selected"])==len(set(inv["selected"])),"overlapping or repeated host inventory")
            host_rows.append({**row,"source_inventory":inv})
        except (ValueError,OSError,KeyError) as exc:errors.append(str(exc)[:1500])
    profile=load(HERE/"PROFILE.json")
    original={"status":"OPTIONAL_HISTORICAL_NOT_EXECUTED","mandatory":False,"qualification":"NOT_ESTABLISHED","source_lock":"verification/direct-arithmetic-window/SOURCE_LOCK.json",
              "guard":profile["external_original"],"full_workflow":".github/workflows/direct-arithmetic-window-review.yml",
              "no_claim":"Compact/native epoch is not the full original source."}
    current_host=[r for r in host_rows if r["epoch"]["id"]=="historical-host"]
    preimport_host=[r for r in host_rows if r["epoch"]["id"]=="preimport-host"]
    def complete(rows):
        if not (len(rows)==2 and {x["lane"] for x in rows}=={0,1} and all(x["complete_partition"] for x in rows) and rows[0]["epoch"]==rows[1]["epoch"]):
            return False
        a,b=(r["source_inventory"] for r in rows)
        return (set(a["selected"])==set(b["other_partitions"]) and set(b["selected"])==set(a["other_partitions"])
                and a["not_in_host_library"]==b["not_in_host_library"] and
                len(a["selected"])+len(b["selected"])+len(a["not_in_host_library"])==a["local_source_files"]==b["local_source_files"])
    write(out/"EPOCH_COVERAGE.json",{"identity":ident,"historical_host":current_host,"preimport_host":preimport_host,"original_direct":original,
          "historical_host_complete":complete(current_host),"preimport_host_complete":complete(preimport_host),
          "epoch_join":"NO_PROOF_TRANSPORT; COMPARE_TYPES_AND_EDGES_SEPARATELY","host_errors":errors,"proof_acceptance":False})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("out",type=Path);a.add_argument("host",type=Path)
    a.add_argument("--resume",type=Path);a.add_argument("--compare",type=Path)
    a.add_argument("--seconds",type=int,default=900);a.add_argument("--logs-only",action="store_true")
    x=a.parse_args()
    require(0<x.seconds<=21600,"invalid collection slice")
    if x.logs_only:
        out=safe_output(x.out);capture(out,identity(),x.resume,x.compare,x.seconds);seal(out)
    else:harvest(x.out,x.host,x.resume,x.compare,x.seconds)
