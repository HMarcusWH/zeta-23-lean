"""Immutable successor policy. Legacy policy defaults are never overridden."""
from __future__ import annotations
from pathlib import Path
import re
from ..opica_round7_unified_compression.common import REPO,load,sha,digest,require,identity,git,AXIOMS
from ..opica_round7_unified_compression import common as base
HERE=Path(__file__).resolve().parent
PROFILE="OPICA_R7_MINIMUM_SUFFICIENT_V1"
VERIFICATION=REPO/"verification/opica-round7-minimum-sufficient"
OPEN={"RH":"OPEN","C1":"OPEN","Step4":"OPEN"}
POLICY_FILES=("PROFILE.json","TARGETS.json","SEARCH_BUDGETS.json","INTERFACE_TEMPLATES.json",
              "HISTORICAL_LEADS.json","ABLATION_POLICY.json","BENCHMARK_POLICY.json","ACCEPTANCE.json","BUILD_CONTRACT.json","ANCHORS.json","V2_REPAIR_EVIDENCE.json","HISTORICAL_TARGET_SUCCESSOR_V4.json","HISTORICAL_TARGET_SUCCESSOR_V5.json")

def read(name):
    require(name in POLICY_FILES,"unreviewed MSM policy path")
    return load(HERE/name)

def policy_digest():
    return digest({n:sha(HERE/n) for n in POLICY_FILES})

def targets(scope="research"):
    t=read("TARGETS.json")
    require(scope in {"research","canary"},"unknown MSM target scope")
    return t["canary_targets"] if scope=="canary" else t["targets"]+read("HISTORICAL_TARGET_SUCCESSOR_V4.json")["targets"]+read("HISTORICAL_TARGET_SUCCESSOR_V5.json")["targets"]

def modules(scope="research"):
    t=read("TARGETS.json")
    return t["canary_modules"] if scope=="canary" else {**t["proposition_modules"],**read("HISTORICAL_TARGET_SUCCESSOR_V4.json")["proposition_modules"],**read("HISTORICAL_TARGET_SUCCESSOR_V5.json")["proposition_modules"]}

def type_targets(scope="research"):
    return [t for t in targets(scope) if t["kind"]=="type"]

def historical_leads():
    v4=read("HISTORICAL_TARGET_SUCCESSOR_V4.json")["lead_assignments"]
    v5=read("HISTORICAL_TARGET_SUCCESSOR_V5.json")
    require(not set(v4)&set(v5["lead_assignments"]),"overlapping successor assignments")
    assignments={**v4,**v5["lead_assignments"]}
    original=read("HISTORICAL_LEADS.json")["leads"]
    require(set(assignments)<={x["id"] for x in original if x["target"] is None},"historical successor overwrites existing target")
    return [{**x,"target":assignments[x["id"]],"paths":v5["lead_paths"].get(x["id"],x.get("paths",[]))} if x["id"] in assignments else x for x in original]

def target_by_id(name,scope="research"):
    rows=[t for t in targets(scope) if t["id"]==name]
    require(len(rows)==1,"unreviewed MSM goal")
    return rows[0]

def script(name):
    r=read("TARGETS.json")["sealed_support_scripts"].get(name)
    if r is None:return None
    p=REPO/r["path"]
    require(p.is_relative_to(VERIFICATION/"proofs") and p.is_file() and not p.is_symlink(),"unreviewed support proof source")
    return r,p

def check_contract():
    p=read("PROFILE.json");t=read("TARGETS.json");b=read("BUILD_CONTRACT.json")
    a=read("ABLATION_POLICY.json");budget=read("SEARCH_BUDGETS.json")
    require(p["schema"]==PROFILE and p["claims"]==OPEN and set(p["axioms"])==AXIOMS,
            "MSM profile or axiom policy differs")
    require(p["original_direct"]=="OPTIONAL_HISTORICAL_NO_IMPORT" and not b["original_direct_required"],
            "external original is not mandatory")
    require(git("rev-parse",p["predecessor"]+"^{tree}").decode().strip()==p["predecessor_tree"],"V10 predecessor differs")
    git("merge-base","--is-ancestor",p["predecessor"],"HEAD")
    require(len(t["targets"])==b["initial_goal_bodies"]<=budget["max_new_goals_per_batch"]==16,"new body denominator differs")
    successor=read("HISTORICAL_TARGET_SUCCESSOR_V4.json")
    require(successor["schema"]=="OPICA_MSM_HISTORICAL_TARGET_SUCCESSOR_V1" and successor["claims"]==OPEN
            and successor["original_target_count"]==len(t["targets"]) and len(successor["targets"])==1,
            "historical target successor scope differs")
    ids={x["id"] for x in t["targets"]}
    require(len(ids)==len(t["targets"]) and len(t["mandatory_s1"])==5 and set(t["mandatory_s1"])<=ids,
            "S1 target denominator differs")
    require(len(a["cells"])==b["ablation_cells"]==120 and len({c["id"] for c in a["cells"]})==120,
            "ablation denominator differs")
    require(len(a["lanes"])==5 and len(a["caps"])==8 and len(a["policies"])==3,"ablation dimensions differ")
    for l in a["lanes"]:
        require(sum(c["lane"]==l["id"] for c in a["cells"])==24,"ablation lane denominator differs")
    require(len(read("ACCEPTANCE.json")["required"])==13 and len(load(base.HERE/"ACCEPTANCE.json")["required"])==15,
            "combined acceptance gates differ")
    original=load(base.HERE/"TARGETS.json")
    require(len(original["targets"])==36,"V10 target population changed")
    for n in ("TARGETS.json","ROOTS.json","RECEIPTS.json","PREIMPORT_BASELINE.json","SEARCH_BUDGETS.json","BUILD_CONTRACT.json","ACCEPTANCE.json"):
        path=(base.HERE/n).relative_to(REPO).as_posix()
        require(git("show",p["predecessor"]+":"+path)==(REPO/path).read_bytes(),"V10 contract changed: "+n)
    require(len(targets())==len({x["id"] for x in targets()})==15<=budget["max_new_goals_per_batch"],"successor target denominator differs")
    require(set(successor["lead_assignments"].values())=={x["id"] for x in successor["targets"]},"successor lead assignment differs")
    v5=read("HISTORICAL_TARGET_SUCCESSOR_V5.json")
    require(v5["schema"]=="OPICA_MSM_HISTORICAL_TARGET_SUCCESSOR_V2" and v5["claims"]==OPEN
            and v5["parent_target_count"]==13 and len(v5["targets"])==2,"V5 successor scope differs")
    require(set(v5["lead_assignments"])==set(successor["remaining_unassigned"])
            and set(v5["lead_assignments"].values())=={x["id"] for x in v5["targets"]},"V5 historical assignment differs")
    require({x["id"] for x in historical_leads() if x["mandatory"] and x["target"] is None}==set(v5["remaining_unassigned"]),"historical blockers changed")
    native_paths={a["path"]:a["blob"] for a in v5["source_anchors"]}
    require(len(native_paths)==4,"historical source denominator differs")
    git("merge-base","--is-ancestor",v5["source_head"],"HEAD")
    for path,blob in native_paths.items():
        require(git("rev-parse",v5["source_head"]+":"+path).decode().strip()==blob
                and git("show",v5["source_head"]+":"+path)==(REPO/path).read_bytes(),"historical source changed: "+path)
    for scope in ("research","canary"):
        ms=modules(scope);ts=targets(scope);seen=set()
        require(set(ms)=={x["module"] for x in ts if x["kind"]=="value"},"MSM goal module population differs")
        for trow in ts:
            require(set(trow["prerequisites"])<=seen,"invalid prerequisite order")
            seen.add(trow["id"])
            if trow["kind"]=="type":
                path=trow["module"].replace(".","/")+".lean"
                require(path in native_paths and trow["root"] in trow["exclude_suppliers"],"unreviewed theorem reconstruction")
                continue
            require(trow["kind"]=="value" and ms[trow["module"]]["root"]==trow["root"],"MSM target root mismatch")
            path=REPO/ms[trow["module"]]["path"]
            require(path.is_relative_to(VERIFICATION) and path.is_file() and not path.is_symlink(),"goal source missing")
            data=path.read_text()
            require(not re.search(r"\b(?:sorry|admit|axiom|run_cmd)\b",data),"goal definitions may not contain proof authority")
    anchor=read("ANCHORS.json")
    require(anchor["base"]==p["predecessor"] and anchor["tree"]==p["predecessor_tree"],"anchor epoch differs")
    for row in anchor["repository"]:
        require(git("rev-parse",anchor["base"]+":"+row["path"]).decode().strip()==row["blob"],"pinned anchor blob differs")
    return {"schema":"OPICA_MSM_SOURCE_CONTRACT_V1",**identity(),"profile":PROFILE,
            "policy_sha256":policy_digest(),"source_anchors":len(anchor["repository"]),
            "original_target_count":len(ids),"target_count":len(targets()),"ablation_count":len(a["cells"]),"status":"PASS_POLICY_ONLY","claims":OPEN}
