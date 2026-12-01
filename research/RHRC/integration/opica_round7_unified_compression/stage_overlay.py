"""R7-only stage successor; never mutate the historical native proof projection."""
import argparse
from pathlib import Path
import os
import hashlib
from .common import REPO,load,sha,git,identity,require,write,digest
LEGACY_POLICY=REPO/"verification/opica-round7/COMPATIBILITY.json"
V2_POLICY=REPO/"verification/opica-round7/COMPATIBILITY_V2.json"
POLICY=REPO/"verification/opica-round7/COMPATIBILITY_V3.json"
V3_PATHS={"Zeta23/OPICAFollowup/NativeResolvent.lean","Zeta23/OPICAFollowup/MaskedNativeRate.lean","Zeta23/OPICAFollowup/MultiplicityTail.lean"}
MATHLIB_PIN="56a005855ea17e0b0958f73ec801ae140b0a1679"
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
def validate_policy(m,v2,legacy,parent_blob,legacy_blob):
    require(v2["schema"]=="OPICA_R7_COMPATIBILITY_V2" and v2["parent_blob"]==legacy_blob
            and v2["rows"][:len(legacy["rows"])]==legacy["rows"] and v2["base"]==legacy["base"]
            and v2["compiler"]==legacy["compiler"] and len(v2["rows"])==9
            and len({r["path"] for r in v2["rows"]})==9,"wrong V2 overlay ancestry")
    require(m["schema"]=="OPICA_R7_COMPATIBILITY_V3" and m["parent_blob"]==parent_blob
            and m["rows"][:9]==v2["rows"] and m["base"]==v2["base"]
            and m["compiler"]==v2["compiler"]=="leanprover/lean4:v4.35.0"
            and m["mathlib_commit"]==MATHLIB_PIN,"wrong V3 overlay policy or parent")
    require(len(m["rows"])==12 and len({r["path"] for r in m["rows"]})==12
            and {r["path"] for r in m["rows"][9:]}==V3_PATHS,"compatibility module inventory differs")
    return m

def policy():
    return validate_policy(load(POLICY),load(V2_POLICY),load(LEGACY_POLICY),
                           blob(V2_POLICY.read_bytes()),blob(LEGACY_POLICY.read_bytes()))

def expected_overlay(stage,receipt,m):
    require((stage/"lean-toolchain").read_text().strip()==m["compiler"],"overlay compiler mismatch")
    git("merge-base","--is-ancestor",m["base"],"HEAD")
    expected=dict(receipt["files"]);changes={}
    for r in m["rows"]:
        path=r["path"];source=REPO/path
        require(source.is_file() and not source.is_symlink() and path in expected,"overlay source absent")
        raw=source.read_bytes()
        require(hashlib.sha256(raw).hexdigest()==expected[path],"overlay source receipt differs")
        changes[path]=replacement(raw,r)
        expected[path]=hashlib.sha256(changes[path]).hexdigest()
    require({k for k in expected if expected[k]!=receipt["files"][k]}==set(changes),"overlay scope mismatch")
    return expected,changes

def apply(stage,result):
    original=result/"frontier-source.json";receipt=load(original)
    ident=identity()
    require({k:receipt[k] for k in ident}==ident and inventory(stage)==receipt["files"],"original native stage differs")
    expected,changes=expected_overlay(stage,receipt,policy())
    for path,raw in changes.items():
        dest=stage/path
        require(not dest.is_symlink() and dest.is_file() and dest.read_bytes()==(REPO/path).read_bytes(),"overlay preimage differs")
    for path,raw in changes.items():(stage/path).write_bytes(raw)
    effective=inventory(stage)
    require(effective==expected,"overlay scope or output mismatch")
    write(result/"r7-stage.json",{**receipt,"files":effective,"parent_receipt_sha256":sha(original),"overlay_policy_sha256":sha(POLICY),"overlay_paths":sorted(changes)})
def verify(stage,result):
    r=load(result/"r7-stage.json");base=load(result/"frontier-source.json")
    ident=identity()
    require({k:r[k] for k in ident}==ident,"R7 source identity differs")
    require(r["parent_receipt_sha256"]==sha(result/"frontier-source.json"),"native parent receipt drift")
    require(r["overlay_policy_sha256"]==sha(POLICY),"R7 compatibility policy drift")
    require({k:base[k] for k in ident}==ident,"native parent identity differs")
    expected,changes=expected_overlay(stage,base,policy())
    require(r["files"]==expected and inventory(stage)==expected,"R7 effective source differs from independent overlay reconstruction")
    require(r["overlay_paths"]==sorted(changes),"R7 compatibility delta changed")
    print("R7_EFFECTIVE_STAGE_PASS",r["head"],digest(r["files"]))
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("mode",choices=["apply","verify"]);a.add_argument("stage",type=Path);a.add_argument("result",type=Path)
    x=a.parse_args();(apply if x.mode=="apply" else verify)(x.stage,x.result)
