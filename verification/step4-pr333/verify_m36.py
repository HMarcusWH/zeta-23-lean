"""Validate exact M36 successor scope; run M29's historical gate at M29, not here."""
import json, pathlib, re, subprocess
from m36_policy import *
HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parent.parent

def git(*args):
    return subprocess.check_output(["git","-C",str(REPO),*args], text=True).rstrip("\n")

def read(path):
    return json.loads((HERE/path).read_text())

def main():
    record = read("M36_REPAIRS.json")
    validate_ledger(record)
    require(git("rev-parse",PATCH+"^{tree}") == PATCH_TREE, "repair tree")
    require(git("rev-list","--parents","-n","1",PATCH).split() == [PATCH,PARENT], "repair parent")
    require(git("rev-list","--parents","-n","1","HEAD").split()[1:] == [PATCH], "exact successor parent")
    check_delta(git("diff","--name-status","--no-renames",PARENT,PATCH),"M",REPAIRS)
    check_delta(git("diff","--name-status","--no-renames",PATCH,"HEAD"),"A",METADATA)
    for path, r in record["changed_sources"].items():
        require(git("rev-parse",PARENT+":"+path) == r["old_blob"], "historical blob "+path)
        require(git("rev-parse",PATCH+":"+path) == git("rev-parse","HEAD:"+path) == r["new_blob"], "repair blob "+path)
        before, after = git("show",PARENT+":"+path),git("show",PATCH+":"+path)
        check_headers(path,before,after)
        uncommented = re.sub(r"/-.*?-/","",after,flags=re.S)
        uncommented = re.sub(r"--[^\n]*","",uncommented)
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b",uncommented), "forbidden source marker "+path)
    for path in REPAIRS | METADATA:
        require(git("ls-tree","HEAD","--",path).startswith("100644 blob "), "mode "+path)
    # No inherited tool, registry, expected file, or receipt is changed.
    for name in ("CANDIDATES.json","CONTRACTS.json","SOURCE_LOCK.json","ADDED_PATHS.json",
                 "M15_M22_INTAKE.json","M23_INTAKE.json","M24_M26_INTAKE.json",
                 "RESEARCH_EXTENSION_CONTRACTS.json","M29_REPAIRS.json","verify_contracts.py",
                 "test_intake_gate.py","replay.py","prepare.sh","intake_gate.py"):
        path = PREFIX+name
        require(git("rev-parse",PARENT+":"+path)==git("rev-parse","HEAD:"+path),"historical record "+name)
    lock, reg, cand, ext = (read(n) for n in ("SOURCE_LOCK.json","CONTRACTS.json","CANDIDATES.json","RESEARCH_EXTENSION_CONTRACTS.json"))
    require(len(reg["units"]) == 186 and len({u["contract_id"] for u in reg["units"]}) == 155, "contract inventory")
    require(reg["claim"] == lock["claim"] == ext["claim"] == "RH_OPEN", "claim firewall")
    require(all(u["proof_status"] in {"NOT_COMPILED","OPEN","BLOCKED","NOT_CHECKED"} and u["proof_digest"] is None for u in reg["units"]), "proof status")
    roots = cand["units"]+cand["partial_receivers"]+cand["helper_checks"]+ext["roots"]
    require(all(r["proof_authority"] is False for r in roots), "root authority")
    for scope,count in SCOPE_COUNTS.items():
        require(sum(r["epoch"]=="generic" and r.get("replay_scope","original")==scope for r in roots)==count, "generic denominator")
    for name, freeze in cand["expected_type_sources"].items():
        q=PREFIX+"expected/"+name+".lean"
        require(git("rev-parse","HEAD:"+q)==git("rev-parse",PARENT+":"+q)==git("rev-parse",freeze+":"+q),"immutable expected "+name)
    old=set(read("ADDED_PATHS.json"))
    require(len(old)==245 and REPAIRS<=old, "historical added paths")
    check_delta(git("diff","--name-status","--no-renames",lock["base_commit"],"HEAD"),"A",old|METADATA)
    require(all(git("rev-parse",lock["base_commit"]+":"+q)==git("rev-parse","HEAD:"+q)==b for q,b in lock["reference_blobs"].items()),"original anchor blobs")
    print(json.dumps({"status":"M36_EXACT_SUCCESSOR_SOURCE_PASS","head":git("rev-parse","HEAD"),"tree":git("rev-parse","HEAD^{tree}"),"m29_parent":PARENT,"repair_commit":PATCH,"changed_lean":len(REPAIRS),"new_metadata":len(METADATA),"expected_statement_changes":0,"generic_scopes":SCOPE_COUNTS,"units":186,"proof_authority":False},sort_keys=True))

if __name__=="__main__":
    main()
