"""Inventory exact-head legacy workflow jobs without promoting green wrappers."""
from __future__ import annotations
import argparse
import subprocess
from pathlib import Path
from .common import HERE, identity, load, loads, require, safe_output, write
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
            host_rows.append(row)
        except (ValueError,OSError,KeyError) as exc:errors.append(str(exc)[:1500])
    profile=load(HERE/"PROFILE.json")
    original={"status":"BLOCKED_RESOURCE_UNTIL_PROVISIONED","source_lock":"verification/direct-arithmetic-window/SOURCE_LOCK.json",
              "guard":profile["external_original"],"full_workflow":".github/workflows/direct-arithmetic-window-review.yml",
              "no_claim":"Compact/native epoch is not the full original source."}
    write(out/"LEGACY_WORKFLOW_HARVEST.json",{"identity":ident,"runs":runs,"errors":errors,
          "historical_regression_contract":load(HERE/"historical_regressions.json"),
          "scientific_dispositions":"REQUIRES_JOB_LOG_AND_EVIDENCE_REVIEW","RH":"OPEN"})
    current_host=[r for r in host_rows if r["epoch"]["id"]=="historical-host"]
    preimport_host=[r for r in host_rows if r["epoch"]["id"]=="preimport-host"]
    def complete(rows):
        return len(rows)==2 and {x["lane"] for x in rows}=={0,1} and all(x["complete_partition"] for x in rows) and rows[0]["epoch"]==rows[1]["epoch"]
    write(out/"EPOCH_COVERAGE.json",{"identity":ident,"historical_host":current_host,"preimport_host":preimport_host,"original_direct":original,
          "historical_host_complete":complete(current_host),"preimport_host_complete":complete(preimport_host),
          "epoch_join":"NOT_PERFORMED","proof_acceptance":False})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("out",type=Path);a.add_argument("host",type=Path)
    x=a.parse_args();harvest(x.out,x.host)
