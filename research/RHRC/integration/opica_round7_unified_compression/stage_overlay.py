"""R7-only stage successor; never mutate the historical native proof projection."""
import argparse
from pathlib import Path
import os
import hashlib
from .common import REPO,load,sha,git,identity,require,write,digest
LEGACY_POLICY=REPO/"verification/opica-round7/COMPATIBILITY.json"
POLICY=REPO/"verification/opica-round7/COMPATIBILITY_V2.json"
def inventory(stage):
    result={}
    for directory,dirs,files in os.walk(stage):
        dirs[:]=sorted(n for n in dirs if n!=".lake")
        for n in dirs+files:
            require(not (Path(directory)/n).is_symlink(),"linked staged source")
        for n in sorted(files):
            path=Path(directory)/n
            require(path.suffix not in {".olean",".ilean",".so",".dll"},"compiled object in source inventory")
            result[path.relative_to(stage).as_posix()]=sha(path)
    return result
def blob(raw):
    return hashlib.sha1(("blob "+str(len(raw))+"\0").encode()+raw).hexdigest()
def replacement(raw,row):
    require(blob(raw)==row["before"],"overlay preimage mismatch "+row["path"])
    for edit in row["replacements"]:
        a,b=edit["before"].encode(),edit["after"].encode()
        require(raw.count(a)==1,"nonunique overlay edit")
        raw=raw.replace(a,b)
    require(blob(raw)==row["after"],"overlay output mismatch")
    return raw
def apply(stage,result):
    original=result/"frontier-source.json";receipt=load(original)
    ident=identity()
    require({k:receipt[k] for k in ident}==ident and inventory(stage)==receipt["files"],"original native stage differs")
    m=load(POLICY);legacy=load(LEGACY_POLICY)
    require(m["schema"]=="OPICA_R7_COMPATIBILITY_V2" and m["parent_blob"]==blob(LEGACY_POLICY.read_bytes())
            and m["rows"][:len(legacy["rows"])]==legacy["rows"] and m["base"]==legacy["base"]
            and m["compiler"]==legacy["compiler"],"wrong overlay policy or parent")
    require(len(m["rows"])==9 and len({r["path"] for r in m["rows"]})==9,"compatibility module inventory differs")
    require((stage/"lean-toolchain").read_text().strip()==m["compiler"],"overlay compiler mismatch")
    git("merge-base","--is-ancestor",m["base"],"HEAD")
    changes={}
    for r in m["rows"]:
        dest=stage/r["path"]
        require(not dest.is_symlink() and dest.is_file(),"overlay preimage absent")
        require(dest.read_bytes()==(REPO/r["path"]).read_bytes(),"overlay source differs")
        changes[r["path"]]=replacement(dest.read_bytes(),r)
    for path,raw in changes.items():(stage/path).write_bytes(raw)
    effective=inventory(stage)
    require(set(effective)==set(receipt["files"]) and {k for k in effective if effective[k]!=receipt["files"][k]}==set(changes),"overlay scope mismatch")
    write(result/"r7-stage.json",{**receipt,"files":effective,"parent_receipt_sha256":sha(original),"overlay_policy_sha256":sha(POLICY),"overlay_paths":sorted(changes)})
def verify(stage,result):
    r=load(result/"r7-stage.json");base=load(result/"frontier-source.json")
    ident=identity()
    require({k:r[k] for k in ident}==ident,"R7 source identity differs")
    require(r["parent_receipt_sha256"]==sha(result/"frontier-source.json"),"native parent receipt drift")
    require(r["overlay_policy_sha256"]==sha(POLICY),"R7 compatibility policy drift")
    require(inventory(stage)==r["files"],"R7 effective source changed")
    require(set(r["files"])==set(base["files"]) and {k for k in r["files"] if r["files"][k]!=base["files"][k]}==set(r["overlay_paths"]),"R7 compatibility delta changed")
    print("R7_EFFECTIVE_STAGE_PASS",r["head"],digest(r["files"]))
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("mode",choices=["apply","verify"]);a.add_argument("stage",type=Path);a.add_argument("result",type=Path)
    x=a.parse_args();(apply if x.mode=="apply" else verify)(x.stage,x.result)
