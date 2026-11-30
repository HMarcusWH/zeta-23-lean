"""Exact-head canary authorization. Never treat a skipped/old attempt as PASS."""
import argparse
import io
import os
import subprocess
import zipfile
from pathlib import Path
from .common import HERE,identity,load,loads,require,write,sha,digest
from .transport import verify
REPO_SLUG="HMarcusWH/zeta-23-lean"
REPAIR="repair/post331-consolidation-20261130"
WORKFLOW="opica-round7-unified-compression.yml"
REQUIRED={"contracts","native-preflight","target-preflight","archive-canary","pipeline-canary"}
PARTITIONS={"arithmetic","native-0","native-1","native-2","propositions-0","propositions-1","propositions-2"}
def api(path):
    return loads(subprocess.check_output(["gh","api","repos/"+REPO_SLUG+"/"+path],timeout=90))
def run_identity():
    return {**identity(),"run":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"]}
def artifact(run,name):
    found=[]
    for page in range(1,11):
        a=api(f"actions/runs/{run}/artifacts?per_page=100&page={page}")["artifacts"]
        found.extend(x for x in a if x["name"]==name and not x["expired"])
        if len(a)<100:break
    require(len(found)==1,"missing or ambiguous same-attempt artifact: "+name)
    x=found[0]
    require(x["workflow_run"]["id"]==int(run) and x["workflow_run"]["head_sha"]==identity()["head"],"artifact producer differs")
    raw=subprocess.check_output(["gh","api",f"repos/{REPO_SLUG}/actions/artifacts/{x['id']}/zip"],timeout=120)
    import hashlib
    require(x.get("digest")=="sha256:"+hashlib.sha256(raw).hexdigest(),"artifact archive digest differs")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        require(len(z.infolist())==1 and z.infolist()[0].file_size<1048576,"authorization archive inventory differs")
        return loads(z.read(z.infolist()[0]))
def contracts(out):
    write(out,{"schema":"OPICA_R7_CONTRACT_ATTEMPT_V1",**run_identity(),"status":"PASS"})
def attempt():
    r=run_identity()
    row=artifact(r["run"],f"round7-contracts-{r['run']}-{r['attempt']}")
    require(row=={"schema":"OPICA_R7_CONTRACT_ATTEMPT_V1",**r,"status":"PASS"},
            "full same-attempt contract rerun required")
def gate(out,receipts_path):
    statuses=loads(os.environ["UPSTREAM"])
    reason=None
    receipts={}
    try:
        attempt()
        from .gate_receipts import collect
        receipts=collect(receipts_path)
    except (ValueError,OSError,KeyError,subprocess.SubprocessError) as exc:reason=str(exc)[:1200]
    passed=reason is None and set(statuses)==REQUIRED and all(statuses[k]["result"]=="success" for k in REQUIRED)
    write(out,{"schema":"OPICA_R8_CANARY_GATE_V1",**run_identity(),"branch":REPAIR,
              "status":"PASS" if passed else "BLOCKED","jobs":statuses,"receipts":receipts,"attempt_error":reason,"RH":"OPEN",
              "authority":"EXACT_HEAD_HOSTED_PREFLIGHT_ONLY"})
    require(passed,"at least one canary or preflight is incomplete")
def authorized(row,run):
    ident=identity()
    require(row["schema"]=="OPICA_R8_CANARY_GATE_V1" and row["status"]=="PASS" and row["RH"]=="OPEN"
        and row["branch"]==REPAIR and all(row[k]==v for k,v in ident.items())
        and row["run"]==str(run["id"]) and row["attempt"]==str(run["run_attempt"])
        and set(row["jobs"])==REQUIRED and all(x["result"]=="success" for x in row["jobs"].values()),
        "canary gate does not authorize this source")
    from .gate_receipts import check
    check(row["receipts"],{**ident,"run":str(run["id"]),"attempt":str(run["run_attempt"])})
def launch(out=None):
    attempt()
    ident=identity()
    require(os.environ["GITHUB_REF_NAME"]=="run/opica-r7-"+ident["head"],"explicit launch ref required")
    runs=api(f"actions/workflows/{WORKFLOW}/runs?branch=repair%2Fpost331-consolidation-20261130&head_sha={ident['head']}&per_page=100")["workflow_runs"]
    candidates=[r for r in runs if r["head_sha"]==ident["head"] and r["head_branch"]==REPAIR and r["event"]=="push"
                and r["status"]=="completed" and r["conclusion"]=="success"]
    require(bool(candidates),"no completed successful exact-head canary workflow; launch refused")
    run=max(candidates,key=lambda r:r["id"])
    row=artifact(run["id"],f"round7-canary-gate-{run['id']}-{run['run_attempt']}")
    authorized(row,run)
    jobs=api(f"actions/runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100")["jobs"]
    wanted={"contracts","native-preflight","archive-canary","pipeline-canary","canary-summary"}|{"target-preflight ("+x+")" for x in PARTITIONS}
    for name in wanted:
        require(sum(j["name"]==name and j["conclusion"]=="success" for j in jobs)==1,"missing successful canary job: "+name)
    import tempfile
    from .canonical_intake import collect,require_fresh
    with tempfile.TemporaryDirectory(prefix="r10-canonical-launch-") as tmp:
        path=Path(tmp)/"evidence";collect(path);canonical=require_fresh(path,ident)
    if out is not None:write(out,{"schema":"OPICA_R10_LAUNCH_AUTHORIZATION_V1",**run_identity(),
        "canary_run":run["id"],"canary_attempt":run["run_attempt"],"canary_gate_sha256":digest(row),
        "canonical":canonical,"RH":"OPEN","status":"PASS"})
    print("PASS_EXACT_HEAD_CANARY_AUTHORIZATION",ident,run["id"],run["run_attempt"])
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("mode",choices=["contracts","attempt","gate","launch"]);p.add_argument("output",type=Path,nargs="?");p.add_argument("--receipts",type=Path)
    a=p.parse_args()
    if a.mode=="contracts":contracts(a.output)
    elif a.mode=="attempt":attempt()
    elif a.mode=="gate":gate(a.output,a.receipts)
    else:launch(a.output)
