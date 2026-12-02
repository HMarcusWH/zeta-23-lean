"""M39 source-only successor policy; no proof authority."""
import re
from m36_policy import require,check_delta,parse_axiom_report
PARENT="bc8d5226f006d2db2c2e05a22e48249dd59b2ba4"
FREEZE="6b2e219f8984022e64e4c7126b36cc64a80ae158"
PATCH="783ebc43c0e7ede6df34f82bb523c2743b9deafe"
PATCH_TREE="5277817f2e2a6d9f308112e59eaa5bce6dd51d27"
PREFIX="verification/step4-pr333/"
REPAIRS=frozenset(["Zeta23/Step4Compression/Analytic/GWIN/GammaMoments.lean","Zeta23/Step4Compression/Weighted/S2/SelectedPrimeLandau.lean","Zeta23Arithmetic/Research/Step4Compression/Continuation/M21PreSpreadCandidates.lean","Zeta23Arithmetic/Research/Step4Compression/S3/Targets.lean","Zeta23Arithmetic/Research/Step4Compression/S34/DefectDefinitions.lean","Zeta23Arithmetic/Research/Step4Compression/S34/JointCoverage.lean","Zeta23Arithmetic/Research/Step4Compression/S34/JointDefinitions.lean","Zeta23Arithmetic/Research/Step4Compression/S34Slack/BalancedResidual.lean","Zeta23Arithmetic/Research/Step4Compression/S4Q/ActualCovolume.lean","Zeta23Arithmetic/Research/Step4Compression/S4Q/ActualHeight.lean"])
EXPECTED=frozenset(["GammaOriginalExpected","GammaSuccessorExpected","QuotientHeightExpected","WeightedExpected"])
EXPECTED_PATHS=frozenset(PREFIX+"expected/"+n+".lean" for n in EXPECTED)
METADATA=frozenset(["verification/step4-pr333/M39_REPAIRS.json","verification/step4-pr333/M39_REPAIR_NOTES.md","verification/step4-pr333/m39_policy.py","verification/step4-pr333/verify_m39.py","verification/step4-pr333/prepare_m39.sh","verification/step4-pr333/replay_m39.py","verification/step4-pr333/test_m39.py"])
SCOPE_COUNTS={"compact/original":56,"compact/continuation":12,"compact/continuation-attributed":2}
INTAKE_PATH="Zeta23Arithmetic/Research/Step4Compression/Continuation/M21PreSpreadCandidates.lean"
INTAKE_OLD="b572b45438ce2c3140e8edc4991597198c351658"
INTAKE_NEW="05797c980d58ccb04d8cc1e4eb24d50544a3b7d1"

def validate_ledger(r):
    require(r["schema"]=="STEP4_PR333_M39_COMPACT_REPAIR_V1","schema")
    require(r["status"]=="REPAIR_CANDIDATE_UNCOMPILED" and r["proof_authority"] is False
        and r["supplier_promotions"]==0 and r["original_contract_units"]==186
        and r["original_parent_contracts"]==155 and r["qualification"]=="STOCK_PROVISIONAL_ONLY"
        and r["dependency_closure"]==r["alternate_kernel"]=="PENDING" and r["execution"]=="MANUAL_PENDING","authority")
    require((r["parent_m37"],r["lexical_freeze"],r["source_repair_commit"],r["source_repair_tree"])==(PARENT,FREEZE,PATCH,PATCH_TREE),"pins")
    require(r["diagnostic_run"]==46774280741 and r["diagnostic_jobs"]=={"compact_stock":143208699266,"compact_independent":143208699372,"compact_continuation":143270303785,"compact_attributed":143270303700}
        and r["historical_artifacts"]=={"compact_stock":15636145299,"compact_independent":15629506897,"compact_continuation":15618433979,"compact_attributed":15628826813},"diagnostic receipts")
    require(r["scope_counts"]==SCOPE_COUNTS and r["target_definitions"]==22
        and r["expected_statement_body_changes"]==0,"scope")
    require(set(r["changed_sources"])==REPAIRS and set(r["expected_repairs"])==EXPECTED
        and set(r["metadata_paths"])==METADATA and len(r["metadata_paths"])==len(METADATA),"inventory")
    for x in list(r["changed_sources"].values())+list(r["expected_repairs"].values()):
        require(all(re.fullmatch(r"[a-f0-9]{40}",x[k]) for k in ("old_blob","new_blob"))
                and x["old_blob"]!=x["new_blob"],"blob")
    for name,x in r["expected_repairs"].items():
        kind={"QuotientHeightExpected":"INNER_SCOPE_AND_WHITESPACE","WeightedExpected":"CCM_NAMESPACE"}.get(name,"WHITESPACE")
        require(x["new_freeze"]==FREEZE and x["kind"]==kind and re.fullmatch(r"[a-f0-9]{40}",x["old_freeze"]),"freeze")
    require(r["exact_prior_intake_replacement"]=={"path":INTAKE_PATH,"original_blob":INTAKE_OLD,
        "repaired_blob":INTAKE_NEW,"classification":"ATTRIBUTED_REPAIR_CANDIDATE_UNCOMPILED"},"M21 replacement")

def strip_ws(s):
    return re.sub(r"\s+","",s)

def check_expected(name,before,after):
    require(name in EXPECTED and before!=after,"expected repair identity")
    if name=="QuotientHeightExpected":
        before=before.replace("open scoped Matrix ComplexOrder BigOperators",
                              "open scoped Matrix ComplexOrder BigOperators InnerProductSpace")
    if name=="WeightedExpected":
        before=before.replace("open Zeta23Arithmetic.Principal","open Zeta23Arithmetic.Principal Zeta23.CCM")
    require(strip_ws(before)==strip_ws(after),"unexpected proposition-source change "+name)

def check_source(path,before,after):
    require(path in REPAIRS and before!=after,"source repair identity")
    if path.endswith(("/JointDefinitions.lean","/Targets.lean")):
        before=before.replace("open scoped Matrix ComplexOrder BigOperators",
                              "open scoped Matrix ComplexOrder BigOperators InnerProductSpace Fint")
        require(strip_ws(before)==strip_ws(after),"definition scope delta")
    elif path.endswith("/DefectDefinitions.lean"):
        before=before.replace("open scoped Matrix ComplexOrder BigOperators",
                              "open scoped Matrix ComplexOrder BigOperators InnerProductSpace")
        require(strip_ws(before)==strip_ws(after),"defect definition scope delta")
    elif path.endswith("/JointCoverage.lean"):
        before=before.replace("open scoped Matrix ComplexOrder BigOperators",
                              "open scoped Matrix ComplexOrder BigOperators Fint")
        require(strip_ws(before)==strip_ws(after),"coverage scope delta")
    elif path.endswith("/SelectedPrimeLandau.lean"):
        before=before.replace("open Zeta23.Step4Compression.Common Filter Real",
                              "open Zeta23.Step4Compression.Common Filter Real Zeta23.CCM")
        require(strip_ws(before)==strip_ws(after),"selected prime namespace delta")
    else:
        pattern=r"^(?:private )?(?:theorem|lemma)\s+.*?(?=\s*:=\s*by)"
        a=re.findall(pattern,before,re.M|re.S)
        b=re.findall(pattern,after,re.M|re.S)
        require(bool(a) and list(map(strip_ws,a))==list(map(strip_ws,b)),"theorem header delta "+path)
        if path.endswith("/GammaMoments.lean"):
            pat=r"^def momentBound\b.*?(?=^theorem )"
            require(re.findall(pat,before,re.M|re.S)==re.findall(pat,after,re.M|re.S),"moment definition")
        if path==INTAKE_PATH:
            require(before.split("import ",1)[0]==after.split("import ",1)[0],"M21 attribution header")
    clean=re.sub(r"/-.*?-/","",after,flags=re.S)
    clean=re.sub(r"--[^\n]*","",clean)
    require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b",clean),"forbidden marker")
