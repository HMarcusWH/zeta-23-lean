"""Authenticated cross-attempt continuation for compiler evidence, never proof objects."""
from __future__ import annotations
import argparse
import os
import subprocess
from pathlib import Path
from .common import identity,load,loads,require,sha,digest,write,safe_output
from .receipt_intake import safe_zip
from .transport import manifest
REPO_SLUG="HMarcusWH/zeta-23-lean"
def api(path):
    return loads(subprocess.check_output(["gh","api","repos/"+REPO_SLUG+"/"+path],timeout=90))
def stable_epoch(epoch):
    # The source receipt includes transport identities; exact effective files,
    # compiler/package pins and codec are the independent semantic identity.
    keys=("schema","head","tree","compiler","package_lock_sha256","effective_source_digest","exporter_sha256","codec_sha256","run")
    return {k:epoch[k] for k in keys}
def verify_authorization(root,prior,current):
    require((root.parent/"CHECKPOINT_AUTHORIZATION.json").is_file(),"checkpoint epoch/run/attempt mismatch")
    a=load(root.parent/"CHECKPOINT_AUTHORIZATION.json")
    require(a["schema"]=="OPICA_R8_CHECKPOINT_TRANSPORT_V1" and a["status"]=="AUTHENTICATED_PRIOR_ATTEMPT"
            and a["producer_epoch"]==prior and a["head"]==current["head"] and a["run"]==current["run"]
            and a["consumer_attempt"]==current["attempt"] and prior["run"]==current["run"]
            and int(prior["attempt"])<int(current["attempt"]) and stable_epoch(prior)==stable_epoch(current),
            "checkpoint epoch/run/attempt mismatch")
    require(sha(root.parent/"producer.zip")==a["archive_sha256"] and digest(manifest(root))==a["expanded_inventory_sha256"],"prior checkpoint bytes differ")
def fetch(out,lane,prefix):
    out=safe_output(out);ident=identity();rid=os.environ["GITHUB_RUN_ID"];attempt=int(os.environ["GITHUB_RUN_ATTEMPT"])
    a={"schema":"OPICA_R8_CHECKPOINT_TRANSPORT_V1",**ident,"run":rid,"consumer_attempt":str(attempt),"status":"NO_PRIOR_ARTIFACT"}
    if attempt<=1:write(out/"CHECKPOINT_AUTHORIZATION.json",a);return
    require(prefix in {"round7-lane","round7-early-compiler"},"unreviewed checkpoint artifact prefix")
    raw=[]
    for page in range(1,11):
        r=api(f"actions/runs/{rid}/artifacts?per_page=100&page={page}")["artifacts"];raw.extend(r)
        if len(r)<100:break
    for old in range(attempt-1,0,-1):
        name=f"{prefix}-{lane}-{rid}-{old}"
        found=[r for r in raw if r["name"]==name and not r["expired"]]
        if not found:continue
        require(len(found)==1,"ambiguous previous compiler artifact")
        row=found[0];producer=api(f"actions/runs/{rid}/attempts/{old}")
        require(row["workflow_run"]["head_sha"]==producer["head_sha"]==ident["head"] and producer["run_attempt"]==old
                and row["workflow_run"]["id"]==int(rid),"checkpoint producer identity differs")
        with (out/"producer.zip").open("xb") as stream:
            subprocess.run(["gh","api",f"repos/{REPO_SLUG}/actions/artifacts/{row['id']}/zip"],stdout=stream,check=True,timeout=900)
        digest_zip=sha(out/"producer.zip");require(row["digest"]=="sha256:"+digest_zip,"checkpoint ZIP digest differs")
        dest=out/"payload";safe_zip(out/"producer.zip",dest)
        prior=load(dest/"epoch.json")
        require(prior["head"]==ident["head"] and prior["tree"]==ident["tree"] and prior["run"]==rid and prior["attempt"]==str(old),"prior compiler epoch differs")
        a.update({"status":"AUTHENTICATED_PRIOR_ATTEMPT","artifact_id":row["id"],"producer_epoch":prior,
            "archive_sha256":digest_zip,"expanded_inventory_sha256":digest(manifest(dest))})
        break
    write(out/"CHECKPOINT_AUTHORIZATION.json",a)
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("out",type=Path);a.add_argument("lane");a.add_argument("prefix")
    x=a.parse_args();fetch(x.out,x.lane,x.prefix)
