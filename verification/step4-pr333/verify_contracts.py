"""Fail-closed, additive source/registry check. Not a proof verifier."""
import json, pathlib, re, subprocess

HERE=pathlib.Path(__file__).resolve().parent
REPO=HERE.parent.parent
def require(condition, message):
    if not condition:
        raise ValueError(message)
def git(*args):
    return subprocess.check_output(["git","-C",str(REPO),*args]).decode().strip()
def load(name):
    return json.loads((HERE/name).read_text())
def main():
    lock=load("SOURCE_LOCK.json")
    reg=load("CONTRACTS.json")
    candidates=load("CANDIDATES.json")
    base=lock["base_commit"]
    parent=lock["frozen_parent_head"]
    require(git("rev-parse",base+"^{tree}")==lock["base_tree"],"base tree")
    require(git("rev-parse",parent+"^{tree}")==lock["frozen_parent_tree"]==lock["base_tree"],"parent tree")
    subprocess.run(["git","-C",str(REPO),"merge-base","--is-ancestor",base,"HEAD"],check=True)
    require(git("rev-list","--parents","-n","1",base).split()[1:]==lock["merge_parents"],"merge parents")
    require(len(lock["reference_blobs"])==61,"anchor count")
    for path,blob in lock["reference_blobs"].items():
        require(git("rev-parse",base+":"+path)==git("rev-parse","HEAD:"+path)==blob,"anchor: "+path)
    diff=[row.split("\t") for row in git("diff","--name-status","--no-renames",base,"HEAD").splitlines()]
    require(all(len(row)==2 and row[0]=="A" for row in diff),"not additive")
    paths={row[1] for row in diff}
    require(paths==set(load("ADDED_PATHS.json")),"file inventory")
    for path in paths:
        require(git("ls-tree","HEAD","--",path).startswith("100644 blob "),"mode: "+path)
    rows=reg["units"]
    units={u["unit_id"]:u for u in rows}
    require(len(rows)==len(units)==186 and len({u["contract_id"] for u in rows})==155,"registry coverage")
    require(len({u["owner"] for u in rows})==13,"owner count")
    require(reg["claim"]==lock["claim"]=="RH_OPEN","claim firewall")
    require(not lock["private_corpus_published"],"private corpus")
    require(all(u["proof_status"] in {"NOT_COMPILED","OPEN","BLOCKED","NOT_CHECKED"} and u["proof_digest"] is None for u in rows),"uncompiled proof status")
    require(all(u["expected_type_digest"] is None for u in rows),"no preclaimed type qualification")
    require(all(x in units for u in rows for k in ("requires_proofs","requires_target_definitions") for x in u[k]),"dependencies")
    frozen=candidates["expected_type_source_commit"]
    subprocess.run(["git","-C",str(REPO),"merge-base","--is-ancestor",frozen,"HEAD"],check=True)
    for p in (HERE/"expected").glob("*.lean"):
        path=p.relative_to(REPO).as_posix()
        require(git("rev-parse","HEAD:"+path)==git("rev-parse",frozen+":"+path),"expected source changed: "+path)
    roots=candidates["units"]
    require(len(roots)==len({r["root"] for r in roots})==29,"root count")
    ids={r["unit_id"] for r in roots}
    require(len(ids)==28,"candidate coverage")
    require(ids=={u["unit_id"] for u in rows if u["implementation_status"]=="CANDIDATE_SOURCE_WRITTEN_UNCOMPILED"},"candidate mapping")
    for r in roots:
        u=units[r["unit_id"]]
        require(r["owner"]==u["owner"] and not r["proof_authority"] and r["status"]=="CANDIDATE_UNCOMPILED","root status")
        require(r["file"] in paths and (REPO/r["file"]).is_file(),"candidate source")
        require(u["role"] in {"SUPPORT_PROOF","CONDITIONAL_PROOF","REQUIRED_SOURCE_JOIN_PROOF","CALIBRATION_PROOF"},"nonproof candidate role")
    for p in paths:
        if p.endswith(".lean"):
            # A lexical guard only; compiler axiom audit is separate.
            src=(REPO/p).read_text()
            src=re.sub(r"/-.*?-/","",src,flags=re.S)
            src=re.sub(r"--[^\n]*","",src)
            require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b",src),"untrusted source marker: "+p)
    print(json.dumps({"status":"SOURCE_SCOPE_AND_INVENTORY_PASS","head":git("rev-parse","HEAD"),
                      "tree":git("rev-parse","HEAD^{tree}"),"added_paths":len(paths),
                      "units":186,"candidate_units":28,"proof_roots":29,
                      "target_definition_units":sum(u["implementation_status"]=="TARGET_DEFINITION_SOURCE_WRITTEN_UNELABORATED" for u in rows),
                      "proof_authority":False},sort_keys=True))
if __name__=="__main__":
    main()
