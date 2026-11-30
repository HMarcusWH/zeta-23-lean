"""Inventory immutable repository sources and explicitly supplied historical bytes."""
from __future__ import annotations
import argparse, hashlib
from pathlib import Path
from .policy import REPO, OPEN, read, policy_digest
from .corpus_input_v2 import artifact_input,validate
from ..opica_round7_unified_compression.launch_guard import run_identity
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
    transport=None;manifest_sha=None;mappings=[];verified=[]
    if external is not None:
        verified,mappings,manifest_sha=validate(external,a)
        transport={"authority":"OPERATOR_LOCAL_INPUT","manifest_sha256":manifest_sha}
    else:
        import tempfile
        with tempfile.TemporaryDirectory(prefix="msm-corpus-input-") as tmp:
            packet,transport=artifact_input(Path(tmp)/"source")
            if packet is not None:verified,mappings,manifest_sha=validate(packet,a)
    supplied={r["id"]:r for r in verified}
    ext=[supplied.get(r["id"],{**r,"status":"SOURCE_MISSING","authority":"NONE"}) for r in a["external"]]
    write(out/"MSM_HISTORICAL_MAPPING.json",{"schema":"OPICA_MSM_HISTORICAL_SOURCE_MAP_V2",
           **run_identity(),"policy_sha256":policy_digest(),"manifest_sha256":manifest_sha,
           "records":mappings,"claims":OPEN})
    with (out/"MSM_SOURCE_CROSSWALK.jsonl").open("xb") as f:
        for r in rows:f.write(canonical(r))
    write(out/"MSM_CORPUS.json",{"schema":"OPICA_MSM_CORPUS_V2",**run_identity(),"policy_sha256":policy_digest(),
         "input_transport":transport,"manifest_sha256":manifest_sha,
         "source_mapping_sha256":sha(out/"MSM_HISTORICAL_MAPPING.json"),
         "repository_count":len(rows),"pinned_anchor_count":len(a["repository"]),"external":ext,
         "status":"PASS_INVENTORY_ONLY","complete":all(r["status"]=="OPERATOR_BYTES_VERIFIED" for r in ext if r["required"]),"claims":OPEN})
    seal(out)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("out",type=Path);p.add_argument("--external",type=Path);x=p.parse_args();intake(x.out,x.external)
