"""Retain the current documentation producer's canonical freshness receipt."""
import argparse,os,subprocess
from pathlib import Path
from .common import identity,load,loads,require,sha,write,safe_output
from .receipt_intake import safe_zip
REPO_SLUG="HMarcusWH/zeta-23-lean"
def api(path):return loads(subprocess.check_output(["gh","api","repos/"+REPO_SLUG+"/"+path],timeout=90))
def collect(out):
    out=safe_output(out);ident=identity();report={"identity":ident,"status":"CANONICAL_PRODUCER_NOT_COMPLETE"}
    try:
        runs=api("actions/workflows/documentation.yml/runs?head_sha="+ident["head"]+"&per_page=100")["workflow_runs"]
        for run in sorted(runs,key=lambda r:r["id"],reverse=True):
            if run["head_sha"]!=ident["head"]:continue
            rid,attempt=run["id"],run["run_attempt"]
            artifacts=api(f"actions/runs/{rid}/artifacts?per_page=100")["artifacts"]
            found=[a for a in artifacts if a["name"]==f"integrated-canonical-{rid}-{attempt}" and not a["expired"]]
            if not found:continue
            require(len(found)==1,"ambiguous canonical producer")
            a=found[0]
            require(a["workflow_run"]["head_sha"]==ident["head"] and a["workflow_run"]["id"]==rid,"canonical producer identity differs")
            archive=out/"canonical.zip"
            with archive.open("xb") as stream:subprocess.run(["gh","api",f"repos/{REPO_SLUG}/actions/artifacts/{a['id']}/zip"],stdout=stream,check=True,timeout=600)
            require(a["digest"]=="sha256:"+sha(archive),"canonical archive digest differs")
            payload=out/"payload";safe_zip(archive,payload)
            path=payload/"canonical-freshness.json";r=load(path)
            require(r["checked_commit"]==ident["head"] and r["checked_tree"]==ident["tree"] and r["run_id"]==str(rid)
                and r["run_attempt"]==str(attempt) and r["candidate_regeneration"]==r["candidate_check"]=="PASS",
                "canonical freshness producer differs")
            require((payload/"generated-state.patch.sha256").read_text().split()==[sha(payload/"generated-state.patch"),"generated-state.patch"],"canonical patch digest differs")
            write(out/"canonical-freshness.json",r)
            report.update({"status":r["current_head_freshness"],"artifact":a["id"],"run":rid,"attempt":attempt,
                           "archive_sha256":sha(archive),"canonical_receipt_sha256":sha(path)})
            break
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError) as exc:report.update({"status":"BLOCKED_CANONICAL_INTAKE","reason":str(exc)[:1200]})
    write(out/"CANONICAL_INTAKE.json",report)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("out",type=Path);collect(p.parse_args().out)
