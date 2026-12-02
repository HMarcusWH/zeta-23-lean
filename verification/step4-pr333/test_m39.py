"""Fail-closed M39 policy tests. Not compiler verification."""
import copy,json,pathlib
from m39_policy import *
r=json.loads((pathlib.Path(__file__).parent/"M39_REPAIRS.json").read_text())
checks=0
def check(ok):
    global checks
    require(ok,"control failure");checks+=1
def reject(f):
    try:f()
    except ValueError:check(True);return
    raise ValueError("accepted mutation")
validate_ledger(r);check(True)
for k,v in [("schema","wrong"),("status","PROVED"),("proof_authority",True),("supplier_promotions",1),
("original_contract_units",185),("original_parent_contracts",154),("parent_m37","0"*40),
("lexical_freeze","0"*40),("source_repair_commit","0"*40),("source_repair_tree","0"*40),
("diagnostic_run",1),("diagnostic_jobs",{}),("historical_artifacts",{}),("scope_counts",{}),
("target_definitions",21),("expected_statement_body_changes",1),("expected_repairs",{}),
("changed_sources",{}),("exact_prior_intake_replacement",{}),("metadata_paths",[]),
("qualification","FINAL"),("dependency_closure","PASS"),("alternate_kernel","PASS"),("execution","PASS")]:
    x=copy.deepcopy(r);x[k]=v;reject(lambda:validate_ledger(x))
for field in ("changed_sources","expected_repairs"):
    for path in sorted(r[field]):
        for key in ("old_blob","new_blob"):
            x=copy.deepcopy(r);x[field][path][key]="invalid";reject(lambda:validate_ledger(x))
        x=copy.deepcopy(r);x[field][path]["new_blob"]=x[field][path]["old_blob"];reject(lambda:validate_ledger(x))
for name in sorted(EXPECTED):
    for k,v in [("new_freeze","0"*40),("kind","SEMANTIC"),("old_freeze","invalid")]:
        x=copy.deepcopy(r);x["expected_repairs"][name][k]=v;reject(lambda:validate_ledger(x))
for paths,status in [(REPAIRS,"M"),(EXPECTED_PATHS,"M"),(METADATA,"A")]:
    rows="\n".join(status+"\t"+q for q in sorted(paths));check_delta(rows,status,paths);check(True)
    reject(lambda:check_delta(rows+"\nM\tother.lean",status,paths))
    reject(lambda:check_delta(rows+"\n"+rows.splitlines()[0],status,paths))
    for q in sorted(paths):
        reject(lambda:check_delta("\n".join(x for x in rows.splitlines() if not x.endswith("\t"+q)),status,paths))
        reject(lambda:check_delta(rows.replace(status+"\t"+q,"D\t"+q),status,paths))
check_expected("GammaOriginalExpected","def p:=exp(1)","def p := exp (1)");check(True)
reject(lambda:check_expected("GammaOriginalExpected","def p:=exp(1)","def p:=exp(2)"))
check_expected("WeightedExpected","open Zeta23Arithmetic.Principal\n def p:=x","open Zeta23Arithmetic.Principal Zeta23.CCM\n def p:=x");check(True)
reject(lambda:check_expected("WeightedExpected","open Zeta23Arithmetic.Principal\n def p:=x","open Zeta23Arithmetic.Principal Zeta23.CCM\n def p:=y"))
check_expected("QuotientHeightExpected","open scoped Matrix ComplexOrder BigOperators\n def p:=x","open scoped Matrix ComplexOrder BigOperators InnerProductSpace\n def p:=x");check(True)
reject(lambda:check_expected("QuotientHeightExpected","open scoped Matrix ComplexOrder BigOperators\n def p:=x","open scoped Matrix ComplexOrder BigOperators InnerProductSpace\n def p:=y"))
print(json.dumps({"status":"PASS","checks":checks,"proof_authority":False,"classification":"POLICY_MUTATION_CONTROLS_NOT_PROOF"},sort_keys=True))
