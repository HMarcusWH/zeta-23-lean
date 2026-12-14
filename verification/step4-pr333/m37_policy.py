"""M37 exact successor policy; no proof authority."""
import re
from m36_policy import require, check_delta, parse_axiom_report
PARENT = "1fe579622a6616fcc021518f51f7c5eec6ea5286"
FREEZE = "93035497cdaf80cf00012eee1eab4c4c480078c8"
PATCH = "cafe3833cd670207a21ba31a3e3c68a085c76b00"
PATCH_TREE = "94c2e2e524db337f8a991f948f456ea3cc5f7fe1"
PREFIX = "verification/step4-pr333/"
REPAIRS = frozenset(["Zeta23/Step4Compression/Weighted/S1/MassCounting.lean","Zeta23/Step4Compression/Native/S5/SlowOrderDefinitions.lean","Zeta23/Step4Compression/Native/S5Prefix/GreenPowers.lean","Zeta23/Step4Compression/Native/S5/GreenOneProof.lean","Zeta23/Step4Compression/Native/S5/QuotientL1.lean","Zeta23/Step4Compression/Native/S5/WindowGeometry.lean","Zeta23/Step4Compression/Native/S5/ObservationRate.lean","Zeta23/Step4Compression/Native/S5/MobiusFactorization.lean","Zeta23/Step4Compression/Native/S5Prefix/OptimizedConfinement.lean","Zeta23/Step4Compression/Native/DirectSampling/ZeroModes.lean"])
EXPECTED = frozenset(["LongBridgeExpected","SmallDivisorExpected","TypeICompleteExpected","VolterraCompleteExpected"])
EXPECTED_PATHS = frozenset(PREFIX+"expected/"+n+".lean" for n in EXPECTED)
METADATA = frozenset(["verification/step4-pr333/M37_REPAIRS.json","verification/step4-pr333/M37_REPAIR_NOTES.md","verification/step4-pr333/m37_policy.py","verification/step4-pr333/verify_m37.py","verification/step4-pr333/test_m37.py","verification/step4-pr333/prepare_m37.sh","verification/step4-pr333/replay_m37.py",".github/workflows/step4-pr333-m37-repair.yml"])
SCOPE_COUNTS = {"native/original":70,"compact/continuation-intake-population":3}

def validate_ledger(r):
    require(r["schema"]=="STEP4_PR333_M37_NATIVE_POPULATION_REPAIR_V1", "schema")
    require(r["status"]=="REPAIR_CANDIDATE_UNCOMPILED"
            and r["proof_authority"] is False and r["supplier_promotions"]==0
            and r["original_contract_units"]==186 and r["original_parent_contracts"]==155
            and r["qualification"]=="STOCK_PROVISIONAL_ONLY"
            and r["dependency_closure"]==r["alternate_kernel"]=="PENDING", "authority")
    require((r["parent_m36"],r["lexical_freeze"],r["source_repair_commit"],r["source_repair_tree"])
            ==(PARENT,FREEZE,PATCH,PATCH_TREE), "source pins")
    require(r["diagnostic_run"]==46888300793 and r["diagnostic_jobs"]==
            {"native_original":143490154160,"compact_population":143490153915}, "diagnostic pins")
    require(r["historical_artifacts"]=={"native_original":{"id":15615621032,"sha256":"6fe46c4257d2b0ebcd15046dc6c976d8622f0f4157a026e4e2265549b021a17a"},"compact_population":{"id":15618630618,"sha256":"6886c843771d5b7301217b6b9efa72e7a329249b9187c0347775ea00647961f1"}}, "artifact pins")
    require(r["scope_counts"]==SCOPE_COUNTS and r["target_definitions"]==5
            and r["expected_statement_changes"]==0, "scope")
    require(set(r["changed_sources"])==REPAIRS and set(r["expected_repairs"])==EXPECTED
            and set(r["metadata_paths"])==METADATA and len(r["metadata_paths"])==len(METADATA), "path inventory")
    for x in list(r["changed_sources"].values())+list(r["expected_repairs"].values()):
        require(all(re.fullmatch(r"[a-f0-9]{40}",x[k]) for k in ("old_blob","new_blob"))
                and x["old_blob"]!=x["new_blob"], "blob record")
    for x in r["expected_repairs"].values():
        require(x["new_freeze"]==FREEZE and x["kind"]=="WHITESPACE_ONLY_REQUIRES_ELABORATION"
                and re.fullmatch(r"[a-f0-9]{40}",x["old_freeze"]), "expected freeze")

def strip_ws(s):
    return re.sub(r"\s+", "", s)

def check_lexical(before, after):
    require(before!=after and strip_ws(before)==strip_ws(after), "non-whitespace expected change")

def check_source(path,before,after):
    require(before!=after,"empty source change")
    # Definition-only and lexical-only modules must retain every non-whitespace character.
    if path.endswith(("/SlowOrderDefinitions.lean","/ZeroModes.lean","/MobiusFactorization.lean")):
        check_lexical(before,after)
    else:
        pattern=r"^(?:private )?theorem\s+.*?(?=\s*:=\s*by)"
        a=re.findall(pattern,before,re.M|re.S)
        b=re.findall(pattern,after,re.M|re.S)
        require(bool(a) and list(map(strip_ws,a))==list(map(strip_ws,b)), "theorem header change "+path)
        # Non-theorem definitions and imports are preserved exactly modulo spacing.
        defs=r"^(?:private )?def\s+.*?(?=^(?:private )?(?:def|theorem)\s|^/-|^end\b|\Z)"
        require(list(map(strip_ws,re.findall(defs,before,re.M|re.S)))==
                list(map(strip_ws,re.findall(defs,after,re.M|re.S))), "definition change "+path)
    clean=re.sub(r"/-.*?-/","",after,flags=re.S)
    clean=re.sub(r"--[^\n]*","",clean)
    require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b",clean),"forbidden source marker")
