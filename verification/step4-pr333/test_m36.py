"""Fail-closed tests of the M36 successor policy. These are not Lean tests."""
import copy,json,pathlib
from m36_policy import *
record=json.loads((pathlib.Path(__file__).parent/"M36_REPAIRS.json").read_text())
checks=0
def check(ok):
    global checks
    require(ok,"control failure")
    checks+=1
def reject(f):
    try:
        f()
    except ValueError:
        check(True)
        return
    raise ValueError("accepted malformed control")
validate_ledger(record)
check(True)
for key,value in [
    ("schema","other"),("status","PROVED"),("proof_authority",True),
    ("supplier_promotions",1),("original_contract_units",185),
    ("original_parent_contracts",154),("qualification","FINAL"),
    ("dependency_closure","PASS"),("alternate_kernel","PASS"),
    ("parent_m29","0"*40),("source_repair_commit","0"*40),
    ("source_repair_tree","0"*40),("diagnostic_run",1),
    ("diagnostic_jobs",{}),("scope_counts",{"original":41,"continuation":11}),
    ("expected_statement_changes",1),("changed_sources",{}),("metadata_paths",[])]:
    altered=copy.deepcopy(record)
    altered[key]=value
    reject(lambda:validate_ledger(altered))
for path in sorted(REPAIRS):
    for key in ("old_blob","new_blob"):
        altered=copy.deepcopy(record)
        altered["changed_sources"][path][key]="not-a-hash"
        reject(lambda:validate_ledger(altered))
    altered=copy.deepcopy(record)
    altered["changed_sources"][path]["new_blob"]=altered["changed_sources"][path]["old_blob"]
    reject(lambda:validate_ledger(altered))
for paths,status in [(REPAIRS,"M"),(METADATA,"A")]:
    rows="\n".join(status+"\t"+p for p in sorted(paths))
    check_delta(rows,status,paths)
    check(True)
    reject(lambda:check_delta(rows+"\nM\tunexpected.lean",status,paths))
    reject(lambda:check_delta(rows+"\n"+rows.splitlines()[0],status,paths))
    for path in sorted(paths):
        reject(lambda:check_delta("\n".join(line for line in rows.splitlines() if not line.endswith("\t"+path)),status,paths))
        reject(lambda:check_delta(rows.replace(status+"\t"+path,"D\t"+path),status,paths))
root="Zeta23Arithmetic.Example.proof"
prefix="'"+root+"'"
yes=[
    (prefix+" depends on axioms: [propext, Classical.choice, Quot.sound]\n",["Classical.choice","Quot.sound","propext"]),
    (prefix+" depends on axioms: [propext,\n Classical.choice.{u}, Quot.sound.{u_1}]\n",["Classical.choice","Quot.sound","propext"]),
    (prefix+" does not depend on any axioms\n",[]),
    (prefix+" depends on axioms: [Quot.sound]\n",["Quot.sound"]),
]
for txt,wanted in yes:
    check(parse_axiom_report(root,txt)==wanted)
for txt in [
    "", "'Other' depends on axioms: [propext]\n",
    prefix+" depends on axioms: [sorryAx]\n",
    prefix+" depends on axioms: [Evil.Classical.choice]\n",
    prefix+" depends on axioms: [Classical.choice.fake]\n",
    prefix+" depends on axioms: [Classical.choice.{u}.evil]\n",
    prefix+" depends on axioms: [propext, propext]\n",
    prefix+" depends on axioms: [propext, sorryAx]\n",
    prefix+" depends on axioms: [propext\n",
    prefix+" depends on axioms: []\n",
    yes[0][0]+yes[2][0], yes[0][0]+yes[0][0],
    prefix+" depends on axioms: [Quot.sound.{u, v}]\n",
    prefix+" does not depend on any axioms except sorryAx\n",
    prefix+" depends on axioms: [propext] extra text\n"]:
    check(parse_axiom_report(root,txt) is None)
old="theorem p : True := by\n  trivial\n"
check_headers("x.lean",old,old)
check(True)
reject(lambda:check_headers("x.lean",old,old.replace("True","False")))
check_headers("x/GreedySelection.lean","theorem p : (n i-bad i : ℕ) = x := by\n  trivial\n","theorem p : ((n i:ℝ)-(bad i:ℝ)) = x := by\n  trivial\n")
check(True)
check_headers("x/BlockSpectrum.lean","theorem p (hλ : True) : True := by\n  trivial\n","theorem p («hλ» : True) : True := by\n  trivial\n")
check(True)
print(json.dumps({"status":"PASS","checks":checks,"proof_authority":False,"classification":"POLICY_MUTATION_CONTROLS_NOT_PROOF"},sort_keys=True))
