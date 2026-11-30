"""Inventory immutable repository sources and explicitly supplied historical bytes."""
from __future__ import annotations
import argparse, hashlib
from pathlib import Path
from .policy import REPO, OPEN, read, policy_digest
from ..opica_round7_unified_compression.common import git, identity, load, require, safe_output, write, canonical, sha
from ..opica_round7_unified_compression.transport import seal

def intake(out, external=None):
    out=safe_output(out);a=read("ANCHORS.json");base=a["base"]
    rows=[];seen=set()
    for r in a["repository"]:
        raw=git("show",base+":"+r["path"])
        require(git("rev-parse",base+":"+r["path"]).decode().strip()==r["blob"],"anchor mismatch")
        rows.append({**r,"sha256":hashlib.sha256(raw).hexdigest(),"size":len(raw),"status":"PINNED_GIT_BYTES","authority":"SOURCE_ONLY"})
        seen.add(r["path"])
    for line in git("ls-tree","-r","-z",base).split(b"\0"):
        if not line:continue
        meta,p=line.split(b"\t",1);path=p.decode();mode,kind,blob=meta.decode().split()
        if path in seen or kind!="blob" or not path.startswith(("research/RHRC/","docs/","papers/")):continue
        if not path.lower().endswith((".md",".json",".jsonl",".txt",".lean",".py",".tex",".yaml",".yml")):continue
        rows.append({"path":path,"blob":blob,"mode":mode,"status":"PINNED_GIT_OBJECT","authority":"SOURCE_INDEX_ONLY"})
    provided={}
    if external is not None:
        external=external.resolve()
        manifest=load(external/"manifest.json")
        for r in manifest["records"]:
            require(r["id"] not in provided,"duplicate external id")
            path=external/r["path"]
            require(path.resolve().is_relative_to(external) and path.is_file() and not path.is_symlink(),"external path escape")
            require(sha(path)==r["sha256"] and path.stat().st_size==r["size"],"external bytes differ")
            provided[r["id"]]=r
    ext=[]
    for r in a["external"]:
        x=provided.pop(r["id"],None)
        if x is None:ext.append({**r,"status":"SOURCE_MISSING","authority":"NONE"})
        else:
            require(x["uri"]==r["uri"],"external URI mismatch")
            ext.append({**r,"sha256":x["sha256"],"size":x["size"],"status":"OPERATOR_BYTES_VERIFIED","authority":"SOURCE_ONLY"})
    require(not provided,"unreviewed external sources")
    with (out/"MSM_SOURCE_CROSSWALK.jsonl").open("xb") as f:
        for r in rows:f.write(canonical(r))
    write(out/"MSM_CORPUS.json",{"schema":"OPICA_MSM_CORPUS_V1",**identity(),"policy_sha256":policy_digest(),
         "repository_count":len(rows),"pinned_anchor_count":len(a["repository"]),"external":ext,
         "status":"PASS_INVENTORY_ONLY","complete":all(r["status"]=="OPERATOR_BYTES_VERIFIED" for r in ext if r["required"]),"claims":OPEN})
    seal(out)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("out",type=Path);p.add_argument("--external",type=Path);x=p.parse_args();intake(x.out,x.external)
