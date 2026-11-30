"""Inventory exact-head legacy workflow jobs without promoting green wrappers."""
from __future__ import annotations
import argparse
import subprocess
import os
import time
from pathlib import Path
from .common import HERE, identity, load, loads, require, safe_output, write, sha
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

def capture_logs(out,runs):
    """Retain bounded, actual exact-head legacy job logs, not just green wrappers."""
    deadline=time.monotonic()+900;records=[];attempts=0
    for r in runs:
        if "round7-unified-compression" in (r.get("path") or ""):continue
        for job in r.get("jobs",[]):
            if job.get("status")!="completed":continue
            row={"run":r["id"],"attempt":r["run_attempt"],"job":job["id"],"workflow":r["name"],"job_name":job["name"],
                 "conclusion":job["conclusion"],"head":r["head_sha"],"authority":"RAW_LOG_NOT_SCIENTIFIC_VERDICT"}
            if attempts>=40 or time.monotonic()+30>=deadline:
                records.append({**row,"status":"NOT_RUN_LOG_RESOURCE_BUDGET"});continue
            attempts+=1
            file=out/"job-logs"/f"{r['id']}-{r['run_attempt']}-{job['id']}.log";file.parent.mkdir(exist_ok=True)
            try:
                with file.open("xb") as stream:
                    result=subprocess.run(["prlimit","--fsize=16777216","--","gh","api",f"repos/{REPOSITORY}/actions/jobs/{job['id']}/logs"],
                                          stdout=stream,stderr=subprocess.PIPE,timeout=min(90,max(1,int(deadline-time.monotonic()))))
                row.update({"status":"CAPTURED" if result.returncode==0 else "PARTIAL_OR_BLOCKED_LOG",
                            "file":file.relative_to(out).as_posix(),"sha256":sha(file),"bytes":file.stat().st_size})
            except (OSError,subprocess.SubprocessError) as exc:
                row.update({"status":"BLOCKED_LOG","reason":str(exc)[:500]})
                if file.is_file():row.update({"file":file.relative_to(out).as_posix(),"sha256":sha(file),"bytes":file.stat().st_size})
            records.append(row)
    return records

def harvest(out,host):
    out=safe_output(out);ident=identity();runs=[];errors=[]
    try:
        found=pages(f"repos/{REPOSITORY}/actions/runs?head_sha={ident['head']}","workflow_runs")
        for raw in sorted(found,key=lambda x:x["id"]):
            if raw["head_sha"]!=ident["head"]:continue
            if raw["event"] not in {"pull_request","push","workflow_dispatch"}:continue
            record={k:raw.get(k) for k in ("id","name","path","event","head_sha","head_branch","run_attempt","status","conclusion","html_url")}
            try:
                jobs=pages(f"repos/{REPOSITORY}/actions/runs/{raw['id']}/attempts/{raw['run_attempt']}/jobs","jobs")
                record["jobs"]=[{k:j.get(k) for k in ("id","name","status","conclusion","steps","html_url")} for j in jobs]
                record["job_inventory"]="OBSERVED"
            except (ValueError,KeyError,subprocess.SubprocessError) as exc:
                record["job_inventory"]="UNAVAILABLE";record["error"]=str(exc)[:1000]
            record["authority"]="WORKFLOW_METADATA_ONLY_REQUIRES_SCIENTIFIC_HARVEST"
            runs.append(record)
    except (ValueError,KeyError,subprocess.SubprocessError) as exc:
        errors.append(str(exc)[:1800])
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
    write(out/"LEGACY_WORKFLOW_HARVEST.json",{"identity":ident,"runs":runs,"errors":errors,
          "historical_regression_contract":load(HERE/"historical_regressions.json"),
          "actual_job_logs":capture_logs(out,runs),
          "scientific_dispositions":"RAW_LOGS_RETAINED_WHERE_AVAILABLE_REQUIRES_SCIENTIFIC_INTERPRETATION","RH":"OPEN"})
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
          "epoch_join":"NO_PROOF_TRANSPORT; COMPARE_TYPES_AND_EDGES_SEPARATELY","proof_acceptance":False})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("out",type=Path);a.add_argument("host",type=Path)
    x=a.parse_args();harvest(x.out,x.host)
