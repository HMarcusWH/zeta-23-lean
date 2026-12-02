"""M37 policy mutation controls; not Lean certification."""
import copy,json,pathlib
from m37_policy import *
r=json.loads((pathlib.Path(__file__).parent/"M37_REPAIRS.json").read_text())
checks=0
def check(ok):
    global checks
    require(ok,"control failure");checks+=1
def reject(f):
    try: f()
    except ValueError:
        check(True);return
    raise ValueError("accepted malformed control")
validate_ledger(r);check(True)
for key,val in [("schema","wrong"),("status","PROVED"),("proof_authority",True),
("supplier_promotions",1),("original_contract_units",185),("original_parent_contracts",154),
("parent_m36","0"*40),("lexical_freeze","0"*40),("source_repair_commit","0"*40),
("source_repair_tree","0"*40),("diagnostic_run",1),("diagnostic_jobs",{}),
("historical_artifacts",{}),("scope_counts",{}),("target_definitions",4),
("expected_statement_changes",1),("expected_repairs",{}),("changed_sources",{}),
("metadata_paths",[]),("qualification","FINAL"),("dependency_closure","PASS"),("alternate_kernel","PASS")]:
    v=copy.deepcopy(r);v[key]=val;reject(lambda:validate_ledger(v))
for section in ("changed_sources","expected_repairs"):
    for path in sorted(r[section]):
        for key in ("old_blob","new_blob"):
            v=copy.deepcopy(r);v[section][path][key]="invalid";reject(lambda:validate_ledger(v))
        v=copy.deepcopy(r);v[section][path]["new_blob"]=v[section][path]["old_blob"];reject(lambda:validate_ledger(v))
for n in sorted(EXPECTED):
    for k,val in [("new_freeze","0"*40),("kind","semantic"),("old_freeze","invalid")]:
        v=copy.deepcopy(r);v["expected_repairs"][n][k]=val;reject(lambda:validate_ledger(v))
for paths,status in [(REPAIRS,"M"),(EXPECTED_PATHS,"M"),(METADATA,"A")]:
    rows="\n".join(status+"\t"+q for q in sorted(paths));check_delta(rows,status,paths);check(True)
    reject(lambda:check_delta(rows+"\nM\tother.lean",status,paths))
    reject(lambda:check_delta(rows+"\n"+rows.splitlines()[0],status,paths))
    for q in sorted(paths):
        reject(lambda:check_delta("\n".join(x for x in rows.splitlines() if not x.endswith("\t"+q)),status,paths))
        reject(lambda:check_delta(rows.replace(status+"\t"+q,"D\t"+q),status,paths))
check_lexical("log(1+x)","log (1+x)");check(True)
reject(lambda:check_lexical("x<y","x≤y"))
reject(lambda:check_lexical("x","x"))
check_source("Test.lean","theorem p : True := by\n  trivial\n","theorem p : True := by\n  exact True.intro\n");check(True)
reject(lambda:check_source("Test.lean","theorem p : True := by\n  trivial\n","theorem p : False := by\n  trivial\n"))
reject(lambda:check_source("Test.lean","theorem p : True := by\n  trivial\n","theorem p : True := by\n  sorry\n"))
check(parse_axiom_report("X.p","'X.p' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]\n")==["Classical.choice","Quot.sound","propext"])
check(parse_axiom_report("X.p","'X.p' depends on axioms: [sorryAx]\n") is None)
print(json.dumps({"status":"PASS","checks":checks,"proof_authority":False,"classification":"POLICY_MUTATION_CONTROLS_NOT_PROOF"},sort_keys=True))
