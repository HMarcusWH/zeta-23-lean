"""Exact historical-CI hardening successor for OPICA Unified Compression R7.

Authenticate the immutable Round 7 V4 checkpoint, then the independently
enumerated authored successor. Only previously active legacy generated
products may change after sealing. Research artifacts remain external until
a reviewed publication successor explicitly inventories them.
"""
from hashlib import sha256, sha1
from . import round7_scope_v4 as previous
from . import merge_all_scope as integrated
from . import source_scope as combined
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require

BASE = "520400c05b8061f9e2952dcd4aea7b3e52f51086"
BASE_TREE = "a4eab07fb9afc08b9e7d38501068766ebb0bc3d6"
AUTHORED = "3785ea846f79c483fc1cac3492cd6923f759d3de"
AUTHORED_TREE = "da07b8ff0f348dc5a46aaa97739ea9be04ffc4ce"
SELF = "research/RHRC/integration/documentation_combined/round7_scope_v5.py"
POLICY = "research/RHRC/integration/documentation_combined/ROUND7_HARDENED_SCOPE.json"
POLICY_BLOB = "626e9549cf6c10e0310beaaef2ef3e57ffabca26"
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
            ==("ROUND7_HARDENED_SCOPE_V5",BASE,BASE_TREE,AUTHORED,AUTHORED_TREE),"R7 policy identity differs")
    require(old.keys()<=authored.keys(),"R7 removed historical paths")
    adds=authored.keys()-old.keys()
    edits={p for p in old if old[p]!=authored[p]}
    require(adds==set(policy["added"]) and edits==set(policy["edited"]),"R7 authored path delta differs")
    require(all(not p.endswith(".lean") or p.startswith("verification/opica-round7/") for p in edits)
            and all(not p.endswith(".lean") or p.startswith("verification/opica-round7/") for p in adds),
            "R7 production mathematics changed")
    require(all(p not in active for p in adds|edits),"R7 authored source overlaps legacy generated products")
    require(all(authored[p]==tuple(policy["added"].get(p,policy["edited"].get(p))) for p in adds|edits),
            "R7 authored blob differs")
    validator=git(repo,"cat-file","blob",current[SELF][2])
    pin=('POLICY_BLOB = "'+POLICY_BLOB+'"\n').encode("ascii")
    require(validator.count(pin)==1,"R7 validator pin differs")
    template=validator.replace(pin,b'POLICY_BLOB = "<round7-hardened-policy-blob>"\n')
    require(blob_id(template)==policy["validator_template_blob"],"R7 validator template differs")
    new_added=set(historical["delta"]["added"])|adds|{SELF,POLICY}
    new_edited=(set(historical["delta"]["edited"])|edits)-new_added
    historical.update({"checked_commit":head,"checked_tree":combined.value(repo,"rev-parse",head+"^{tree}"),
        "path_policy":sha256(raw).hexdigest(),"round7_source_epoch":"OPICA_UNIFIED_COMPRESSION_R7_V5",
        "round7_hardened_authored":AUTHORED,"round7_hardened_authored_tree":AUTHORED_TREE,
        "delta":{"added":sorted(new_added),"edited":sorted(new_edited),"deleted":[],
                 "generated":sorted(p for p in active if current[p]!=legacy[p])},
        "round7_proof_acceptance":False})
    return historical
