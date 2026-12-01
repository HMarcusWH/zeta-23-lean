"""Exact execution successor for OPICA Unified Compression R7.

Authenticate the immutable Round 7 MSM V1 checkpoint, then the independently
enumerated authored successor. Only previously active legacy generated
products may change after sealing. Research artifacts remain external until
a reviewed publication successor explicitly inventories them.
"""
from hashlib import sha256, sha1
from . import round7_minimum_sufficient_scope_v1 as previous
from . import merge_all_scope as integrated
from . import source_scope as combined
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require

BASE = "760ea35ccf042a603c209d2999cdd1e2633329fe"
BASE_TREE = "df19a968bfbeb44b459f96cb5bf403c0606076f8"
AUTHORED = "e8f069921dd54889ae6f924c28e93d854cd1d7ab"
AUTHORED_TREE = "ccd06bfcc92de0bbb3691587190e7b906792c9e4"
SELF = "research/RHRC/integration/documentation_combined/round7_minimum_sufficient_scope_v2.py"
POLICY = "research/RHRC/integration/documentation_combined/ROUND7_MINIMUM_SUFFICIENT_V2_SCOPE.json"
POLICY_BLOB = "04b8d1171f519b26ae25a502649b3931d33bfc4e"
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
            ==("ROUND7_MINIMUM_SUFFICIENT_V2_SCOPE",BASE,BASE_TREE,AUTHORED,AUTHORED_TREE),"R7 policy identity differs")
    require(old.keys()<=authored.keys(),"R7 removed historical paths")
    adds=authored.keys()-old.keys()
    edits={p for p in old if old[p]!=authored[p]}
    require(adds==set(policy["added"]) and edits==set(policy["edited"]),"R7 authored path delta differs")
    require(all(not p.endswith(".lean") and not p.startswith(("Zeta23/","Zeta23Arithmetic/","Zeta23WindowArithmetic/"))
                and p!="Zeta23.lean" for p in edits), "MSM cannot edit existing Lean source")
    require(all(p.startswith(("research/RHRC/integration/opica_round7_minimum_sufficient/",
                "research/RHRC/integration/opica_round7_unified_compression/")) for p in adds),"MSM V2 unreviewed addition")
    require(all(not p.endswith(".lean") for p in adds),"MSM V2 cannot add Lean source")
    require(all(authored[p][:2]==REGULAR for p in adds|edits),"MSM authored source mode differs")
    require(all(p not in active for p in adds|edits),"R7 authored source overlaps legacy generated products")
    frozen = ["research/RHRC/integration/opica_round7_unified_compression/TARGETS.json","research/RHRC/integration/opica_round7_unified_compression/ROOTS.json","research/RHRC/integration/opica_round7_unified_compression/RECEIPTS.json","research/RHRC/integration/opica_round7_unified_compression/PREIMPORT_BASELINE.json","research/RHRC/integration/opica_round7_unified_compression/CANARY_TARGETS.json","research/RHRC/integration/opica_round7_unified_compression/HISTORICAL_REOPENING.json","research/RHRC/integration/opica_round7_unified_compression/historical_regressions.json"]
    frozen += ["research/RHRC/integration/opica_round7_unified_compression/"+p for p in ("BUILD_CONTRACT.json","ACCEPTANCE.json","SEARCH_BUDGETS.json","PROFILE.json")]
    frozen += ["research/RHRC/integration/opica_round7_minimum_sufficient/"+p for p in (
        "PROFILE.json","TARGETS.json","SEARCH_BUDGETS.json","INTERFACE_TEMPLATES.json",
        "HISTORICAL_LEADS.json","ABLATION_POLICY.json","BENCHMARK_POLICY.json","ACCEPTANCE.json","BUILD_CONTRACT.json","ANCHORS.json")]
    require(all(p in old and old[p] == authored[p] for p in frozen),"MSM changed frozen V10 research or receipt inventory")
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
        "path_policy":sha256(raw).hexdigest(),"round7_source_epoch":"OPICA_R7_MINIMUM_SUFFICIENT_V2",
        "round7_execution_authored":AUTHORED,"round7_execution_authored_tree":AUTHORED_TREE,
        "delta":{"added":sorted(new_added),"edited":sorted(new_edited),"deleted":[],
                 "generated":sorted(p for p in active if current[p]!=legacy[p])},
        "round7_proof_acceptance":False})
    return historical
