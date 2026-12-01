"""Exact MSM V8 successor; V7 remains immutable and fail-closed."""
from hashlib import sha256, sha1
from . import round7_minimum_sufficient_scope_v7 as previous
from . import merge_all_scope as integrated
from . import source_scope as combined
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require

BASE = "eb36df939043d4e76809670c36094e510d1cb408"
BASE_TREE = "df1b1e999060e125c596c0ea4539e55b2eea83b9"
AUTHORED = "1161e43b42bd8d74679171ecce81fd91534d71ef"
AUTHORED_TREE = "760a32844e6a40814c4139bd3694e2911cf6da85"
SELF = "research/RHRC/integration/documentation_combined/round7_minimum_sufficient_scope_v8.py"
POLICY = "research/RHRC/integration/documentation_combined/ROUND7_MINIMUM_SUFFICIENT_V8_SCOPE.json"
POLICY_BLOB = "be5bf76437b5d85255daf8bd6873a05fe9767010"
REGULAR = ("100644", "blob")
EXPECTED_ADDED = {
    "research/RHRC/integration/opica_round7_minimum_sufficient/V8_REPAIR_EVIDENCE.json",
    "research/RHRC/integration/opica_round7_minimum_sufficient/checkpoint_v8.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/corpus_builder_v8.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/falsification_v8.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/historical_end_to_end_v8.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/source_execution_v8.py",
}
EXPECTED_EDITED = {
    ".github/workflows/native-three-proof-review.yml",
    ".github/workflows/opica-round7-unified-compression.yml",
    "research/RHRC/graph/FILE_CLASSES.json",
    "research/RHRC/integration/documentation_combined/merge_all_scope.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/benchmark.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/corpus_input_v2.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/evidence_v2.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/exchange.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/exchange_audit_v4.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/execution_context_v4.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/harvest.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/launch.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/orchestrator.py",
    "research/RHRC/integration/opica_round7_minimum_sufficient/test_msm.py",
    "research/RHRC/integration/opica_round7_unified_compression/harvest.py",
}

def blob_id(raw):
    return sha1(f"blob {len(raw)}\0".encode("ascii")+raw).hexdigest()

def inspect(repo,head):
    require(combined.value(repo,"rev-parse",BASE+"^{tree}")==BASE_TREE,"MSM V8 base tree differs")
    require(combined.value(repo,"rev-parse",AUTHORED+"^{tree}")==AUTHORED_TREE,"MSM V8 authored tree differs")
    git(repo,"merge-base","--is-ancestor",BASE,AUTHORED)
    git(repo,"merge-base","--is-ancestor",AUTHORED,head)
    old=tree(repo,BASE);authored=tree(repo,AUTHORED);current=tree(repo,head)
    historical=previous.inspect(repo,BASE)
    legacy,active,_archive=integrated.baseline(repo)
    require(len(active)==77 and integrated.REGISTERED_SHARDS<=active,"legacy active-product inventory differs")
    mutable=active-integrated.REGISTERED_SHARDS
    require(current.keys()==authored.keys()|{SELF,POLICY} and {SELF,POLICY}.isdisjoint(authored)
            and mutable<=authored.keys(),"MSM V8 current inventory differs")
    changed={p for p in authored if current[p]!=authored[p]}
    require(changed<=mutable,"MSM V8 protected source changed: "+repr(sorted(changed-mutable)))
    require(all(current[p][:2]==REGULAR for p in changed|{SELF,POLICY}),"MSM V8 current mode differs")
    require(current[POLICY]==(*REGULAR,POLICY_BLOB),"MSM V8 policy blob differs")
    raw=git(repo,"cat-file","blob",POLICY_BLOB)
    require(blob_id(raw)==POLICY_BLOB,"MSM V8 policy bytes differ")
    p=load_bytes(raw)
    require(set(p)=={"schema","base","base_tree","authored","authored_tree","added","edited","validator_template_blob"}
            and (p["schema"],p["base"],p["base_tree"],p["authored"],p["authored_tree"])
            ==("ROUND7_MINIMUM_SUFFICIENT_V8_SCOPE",BASE,BASE_TREE,AUTHORED,AUTHORED_TREE),"MSM V8 policy identity differs")
    require(old.keys()<=authored.keys(),"MSM V8 removed historical paths")
    adds=authored.keys()-old.keys();edits={x for x in old if old[x]!=authored[x]}
    require(adds==EXPECTED_ADDED==set(p["added"]) and edits==EXPECTED_EDITED==set(p["edited"]),
            "MSM V8 authored delta differs")
    require(all(x not in active and not x.endswith(".lean") and authored[x][:2]==REGULAR for x in adds|edits),
            "MSM V8 modified mathematical or generated source")
    require(all(authored[x]==tuple(p["added"].get(x,p["edited"].get(x))) for x in adds|edits),
            "MSM V8 authored blob differs")
    validator=git(repo,"cat-file","blob",current[SELF][2])
    pin=('POLICY_BLOB = "'+POLICY_BLOB+'"\n').encode("ascii")
    require(validator.count(pin)==1,"MSM V8 validator pin differs")
    normalized=validator.replace(pin,b'POLICY_BLOB = "<round7-execution-policy-blob>"\n')
    require(blob_id(normalized)==p["validator_template_blob"],"MSM V8 validator template differs")
    new_added=set(historical["delta"]["added"])|adds|{SELF,POLICY}
    new_edited=(set(historical["delta"]["edited"])|edits)-new_added
    historical.update({"checked_commit":head,"checked_tree":combined.value(repo,"rev-parse",head+"^{tree}"),
        "path_policy":sha256(raw).hexdigest(),"round7_source_epoch":"OPICA_R7_MINIMUM_SUFFICIENT_V8",
        "round7_execution_authored":AUTHORED,"round7_execution_authored_tree":AUTHORED_TREE,
        "delta":{"added":sorted(new_added),"edited":sorted(new_edited),"deleted":[],
                 "generated":sorted(x for x in active if current[x]!=legacy[x])},
        "round7_proof_acceptance":False})
    return historical
