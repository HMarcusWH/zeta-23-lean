"""Exact execution successor for OPICA Unified Compression R7.

Authenticate the immutable Round 7 MSM V1 checkpoint, then the independently
enumerated authored successor. Only previously active legacy generated
products may change after sealing. Research artifacts remain external until
a reviewed publication successor explicitly inventories them.
"""
from hashlib import sha256, sha1
from . import round7_minimum_sufficient_scope_v3 as previous
from . import merge_all_scope as integrated
from . import source_scope as combined
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require

BASE = "530442b42a7d2bf380ac0770fde9fd8cf783932a"
BASE_TREE = "60607841879cd24d38ebd8f8bc58c3ffed786dec"
AUTHORED = "3f8a5427bc9623d3c9e99f8bbd1b680d122c2763"
AUTHORED_TREE = "bad6d1656fb4b873e45647b621f63feb186ed35b"
SELF = "research/RHRC/integration/documentation_combined/round7_minimum_sufficient_scope_v4.py"
POLICY = "research/RHRC/integration/documentation_combined/ROUND7_MINIMUM_SUFFICIENT_V4_SCOPE.json"
POLICY_BLOB = "7679a91bb56f873e247ea55d628de18f5cbc6499"
REGULAR = ("100644", "blob")

def blob_id(raw):
    return sha1(f"blob {len(raw)}\0".encode("ascii")+raw).hexdigest()

def check_tree(authored,current,mutable):
    require(current.keys()==authored.keys()|{SELF,POLICY},"R7 source inventory differs")
    require({SELF,POLICY}.isdisjoint(authored) and mutable<=authored.keys(),"invalid successor inventory")
    changed={p for p in authored if current[p]!=authored[p]}
    require(changed<=mutable,"R7 protected source changed: "+repr(sorted(changed-mutable)))
    require(all(current[p][:2]==REGULAR for p in changed|{SELF,POLICY}),"R7 source/product mode differs")
    return changed

def inspect(repo,head):
    require(combined.value(repo,"rev-parse",BASE+"^{tree}")==BASE_TREE,"maintenance checkpoint tree differs")
    require(combined.value(repo,"rev-parse",AUTHORED+"^{tree}")==AUTHORED_TREE,"R7 authored tree differs")
    git(repo,"merge-base","--is-ancestor",BASE,AUTHORED)
    git(repo,"merge-base","--is-ancestor",AUTHORED,head)
    old=tree(repo,BASE);authored=tree(repo,AUTHORED);current=tree(repo,head)
    historical=previous.inspect(repo,BASE)
    legacy,active,_archive=integrated.baseline(repo)
    require(len(active)==77 and integrated.REGISTERED_SHARDS<=active,"legacy active-product inventory differs")
    mutable=active-integrated.REGISTERED_SHARDS
    changed=check_tree(authored,current,mutable)
    require(current[POLICY]==(*REGULAR,POLICY_BLOB),"R7 policy blob differs")
    raw=git(repo,"cat-file","blob",POLICY_BLOB)
    require(blob_id(raw)==POLICY_BLOB,"R7 policy bytes differ")
    policy=load_bytes(raw)
    require(set(policy)=={"schema","base","base_tree","authored","authored_tree","added","edited","validator_template_blob"}
            and (policy["schema"],policy["base"],policy["base_tree"],policy["authored"],policy["authored_tree"])
            ==("ROUND7_MINIMUM_SUFFICIENT_V4_SCOPE",BASE,BASE_TREE,AUTHORED,AUTHORED_TREE),"R7 policy identity differs")
    require(old.keys()<=authored.keys(),"R7 removed historical paths")
    adds=authored.keys()-old.keys()
    edits={p for p in old if old[p]!=authored[p]}
    require(adds==set(policy["added"]) and edits==set(policy["edited"]),"R7 authored path delta differs")
    require(all(not p.endswith(".lean") and not p.startswith(("Zeta23/","Zeta23Arithmetic/","Zeta23WindowArithmetic/"))
                and p!="Zeta23.lean" for p in edits),"MSM V4 cannot edit mathematical Lean source")
    require(adds=={"research/RHRC/integration/opica_round7_minimum_sufficient/HISTORICAL_TARGET_SUCCESSOR_V4.json",
                  "research/RHRC/integration/opica_round7_minimum_sufficient/V4_REPAIR_EVIDENCE.json",
                  "research/RHRC/integration/opica_round7_minimum_sufficient/checkpoint_v4.py",
                  "research/RHRC/integration/opica_round7_minimum_sufficient/exchange_audit_v4.py",
                  "research/RHRC/integration/opica_round7_minimum_sufficient/execution_context_v4.py",
                  "research/RHRC/integration/opica_round7_minimum_sufficient/historical_retrieval_v4.py",
                  "research/RHRC/integration/opica_round7_minimum_sufficient/ordinary_audit_v4.py",
                  "verification/opica-round7-minimum-sufficient/R7Prop_MSM_modern_D_pole_neutral_joint_cap.lean"},
            "MSM V4 unreviewed addition")
    require({p for p in adds if p.endswith(".lean")}=={"verification/opica-round7-minimum-sufficient/R7Prop_MSM_modern_D_pole_neutral_joint_cap.lean"},"V4 unexpected new Lean source")
    require(all(authored[p][:2]==REGULAR for p in adds|edits),"MSM authored source mode differs")
    require(all(p not in active for p in adds|edits),"R7 authored source overlaps legacy generated products")
    frozen = ["research/RHRC/integration/opica_round7_unified_compression/TARGETS.json","research/RHRC/integration/opica_round7_unified_compression/ROOTS.json","research/RHRC/integration/opica_round7_unified_compression/RECEIPTS.json","research/RHRC/integration/opica_round7_unified_compression/PREIMPORT_BASELINE.json","research/RHRC/integration/opica_round7_unified_compression/CANARY_TARGETS.json","research/RHRC/integration/opica_round7_unified_compression/HISTORICAL_REOPENING.json","research/RHRC/integration/opica_round7_unified_compression/historical_regressions.json"]
    frozen += ["research/RHRC/integration/opica_round7_unified_compression/"+p for p in ("BUILD_CONTRACT.json","ACCEPTANCE.json","SEARCH_BUDGETS.json","PROFILE.json")]
    frozen += ["research/RHRC/integration/opica_round7_minimum_sufficient/"+p for p in (
        "PROFILE.json","TARGETS.json","SEARCH_BUDGETS.json","INTERFACE_TEMPLATES.json",
        "HISTORICAL_LEADS.json","ABLATION_POLICY.json","BENCHMARK_POLICY.json","ACCEPTANCE.json","BUILD_CONTRACT.json","ANCHORS.json")]
    frozen += ["verification/opica-round7/COMPATIBILITY.json",
               "research/RHRC/integration/opica_round7_minimum_sufficient/V2_REPAIR_EVIDENCE.json",
               "research/RHRC/integration/documentation_combined/ROUND7_MINIMUM_SUFFICIENT_V2_SCOPE.json",
               "research/RHRC/integration/documentation_combined/round7_minimum_sufficient_scope_v2.py"]
    frozen += ["verification/opica-round7/COMPATIBILITY_V2.json",
               "research/RHRC/integration/opica_round7_minimum_sufficient/V3_REPAIR_EVIDENCE.json",
               "research/RHRC/integration/documentation_combined/ROUND7_MINIMUM_SUFFICIENT_V3_SCOPE.json",
               "research/RHRC/integration/documentation_combined/round7_minimum_sufficient_scope_v3.py"]
    require(all(p in old and old[p] == authored[p] for p in frozen),"MSM changed frozen research or receipt inventory")
    require(all(authored[p]==tuple(policy["added"].get(p,policy["edited"].get(p))) for p in adds|edits),
            "R7 authored blob differs")
    validator=git(repo,"cat-file","blob",current[SELF][2])
    pin=('POLICY_BLOB = "'+POLICY_BLOB+'"\n').encode("ascii")
    require(validator.count(pin)==1,"R7 validator pin differs")
    template=validator.replace(pin,b'POLICY_BLOB = "<round7-execution-policy-blob>"\n')
    require(blob_id(template)==policy["validator_template_blob"],"R7 validator template differs")
    new_added=set(historical["delta"]["added"])|adds|{SELF,POLICY}
    new_edited=(set(historical["delta"]["edited"])|edits)-new_added
    historical.update({"checked_commit":head,"checked_tree":combined.value(repo,"rev-parse",head+"^{tree}"),
        "path_policy":sha256(raw).hexdigest(),"round7_source_epoch":"OPICA_R7_MINIMUM_SUFFICIENT_V4",
        "round7_execution_authored":AUTHORED,"round7_execution_authored_tree":AUTHORED_TREE,
        "delta":{"added":sorted(new_added),"edited":sorted(new_edited),"deleted":[],
                 "generated":sorted(p for p in active if current[p]!=legacy[p])},
        "round7_proof_acceptance":False})
    return historical
