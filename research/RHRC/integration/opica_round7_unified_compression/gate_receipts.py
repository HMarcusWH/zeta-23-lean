"""Small exact-source receipt for each actually executed hosted canary."""
from __future__ import annotations
import argparse,os
from pathlib import Path
from .common import identity,load,require,sha,write
PARTITIONS={"arithmetic","native-0","native-1","native-2","propositions-0","propositions-1","propositions-2"}
NAMES={"native-preflight","archive-canary","pipeline-canary"}|{"target-"+n for n in PARTITIONS}
def run_identity():
    return {**identity(),"run":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"]}
def emit(name,out):
    require(name in NAMES,"unknown canary receipt")
    temp=Path(os.environ["RUNNER_TEMP"]);files=[];ident=identity()
    if name=="native-preflight":
        path=temp/"r7-preflight/PREFLIGHT.json";r=load(path)
        require(r["status"]=="PASS" and r["automatic_cross_library_retrieval"] and r["provider_recomposition"],"native canary result incomplete")
        files=[path]
    elif name=="archive-canary":
        path=temp/"r7-history/RECEIPT_COMPATIBILITY.json";r=load(path)
        scale=temp/"r7-scale/SCALE_CANARY.json";s=load(scale)
        require(r["complete"] is True and s["status"]=="PASS_HISTORICAL_SCALE_AND_SUPPORT_SERIALIZATION_ONLY"
                and len(s["measurements"])==9 and s["declarations"]==208239,"archive/scale canary incomplete")
        files=[path,scale]
    elif name=="pipeline-canary":
        path=temp/"r7-pipeline-canary/PIPELINE_CANARY.json";r=load(path)
        require(r["status"]=="PASS_PRODUCTION_PIPELINE_CANARY_ONLY" and all(r[k]==v for k,v in ident.items())
                and all(r.get(k) is True for k in ("two_generation_replay","general_provider_consequence","actual_compiler_join","capsule_equivalence","independent_discovery","independent_generation_assurance","early_qualification_interface")),"full pipeline canary incomplete")
        capsule=temp/"r7-pipeline-canary/CAPSULE_CANARY.json";c=load(capsule)
        require(c["status"]=="PASS_ACTUAL_COMPLETE_CANDIDATE_EQUIVALENCE" and c["frozen_candidates"]>0
                and c["attempted_candidates"]==len(c["candidate_ids"])>=c["frozen_candidates"],"capsule population receipt incomplete")
        assurance=temp/"r7-pipeline-canary/GENERATION_ASSURANCE_CANARY.json"
        require(load(assurance)["status"]=="PASS_EXACT_GENERATION_RECONCILIATION","generation assurance canary absent")
        early=temp/"r7-pipeline-canary/EARLY_QUALIFICATION_CANARY.json"
        require(load(early)["status"]=="PASS_ACTUAL_EARLY_INTERFACE_SAME_GRAPH_FIXTURE","actual early interface canary absent")
        files=[path,capsule,assurance,early,temp/"r7-authority/GLOBAL_FREEZE.json"]
    else:
        path=temp/"r7-target-preflight/TARGET_PREFLIGHT.json";r=load(path)
        part=name.removeprefix("target-")
        require(r["status"]=="PASS_TARGET_SOURCE_ONLY" and r["partition"]==part and all(r[k]==v for k,v in ident.items()),"target preflight incomplete")
        files=[path]
        if part=="arithmetic":
            large=temp/"r7-large-kernel/LARGE_KERNEL_CANARY.json";l=load(large)
            require(l["status"]=="PASS_ACTUAL_LARGE_STOCK_REPLAY_ONLY" and l["declarations"]>=100000 and all(l[k]==v for k,v in ident.items()),"large arithmetic replay incomplete")
            files.append(large)
    if name!="archive-canary":
        stage=temp/"result/r7-stage.json";r=load(stage)
        require(all(r[k]==v for k,v in ident.items()),"canary stage source differs")
        files.append(stage)
    write(out,{"schema":"OPICA_R8_CANARY_RECEIPT_V1",**run_identity(),"name":name,"status":"PASS",
        "evidence":{x.relative_to(temp).as_posix():sha(x) for x in files},"RH":"OPEN"})
def check(records,identity):
    require(set(records)==NAMES,"canary evidence denominator differs")
    for name,r in records.items():
        require(r["schema"]=="OPICA_R8_CANARY_RECEIPT_V1" and r["name"]==name and r["status"]=="PASS" and r["RH"]=="OPEN"
                and all(r.get(k)==v for k,v in identity.items()) and bool(r["evidence"]),"canary source/attempt/evidence differs")
        require(all(len(h)==64 and all(c in "0123456789abcdef" for c in h) for h in r["evidence"].values()),"canary evidence hash invalid")
    return records
def collect(root):
    records={}
    for folder in sorted(root.iterdir()) if root.is_dir() else []:
        r=load(folder/"CANARY_RECEIPT.json");require(r["name"] not in records,"duplicate canary receipt");records[r["name"]]=r
    return check(records,run_identity())
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("name");a.add_argument("out",type=Path);x=a.parse_args();emit(x.name,x.out)
