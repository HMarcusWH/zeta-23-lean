"""Exact M39 delta check; historical gates must run at historical commits."""
import json,pathlib,subprocess
from m39_policy import *
HERE=pathlib.Path(__file__).resolve().parent
REPO=HERE.parent.parent
def git(*args):
    return subprocess.check_output(["git","-C",str(REPO),*args],text=True).rstrip("\n")
def read(name): return json.loads((HERE/name).read_text())
def main():
    r=read("M39_REPAIRS.json");validate_ledger(r)
    require(git("rev-parse",PATCH+"^{tree}")==PATCH_TREE,"source tree")
    for a,b in [(PARENT,FREEZE),(FREEZE,PATCH),(PATCH,"HEAD")]:
        require(git("rev-list","--parents","-n","1",b).split()[1:]==[a],"ancestry")
    check_delta(git("diff","--name-status","--no-renames",PARENT,FREEZE),"M",EXPECTED_PATHS)
    check_delta(git("diff","--name-status","--no-renames",FREEZE,PATCH),"M",REPAIRS)
    check_delta(git("diff","--name-status","--no-renames",PATCH,"HEAD"),"A",METADATA)
    for path,x in r["changed_sources"].items():
        require(git("rev-parse",PARENT+":"+path)==git("rev-parse",FREEZE+":"+path)==x["old_blob"],"historical blob "+path)
        require(git("rev-parse",PATCH+":"+path)==git("rev-parse","HEAD:"+path)==x["new_blob"],"repair blob "+path)
        check_source(path,git("show",PARENT+":"+path),git("show",PATCH+":"+path))
    cand=read("CANDIDATES.json")
    prior=read("M37_REPAIRS.json")
    for name,f in cand["expected_type_sources"].items():
        path=PREFIX+"expected/"+name+".lean"
        inherited=prior["expected_repairs"].get(name,{}).get("new_freeze",f)
        require(git("rev-parse",PARENT+":"+path)==git("rev-parse",inherited+":"+path),"historical effective expected "+name)
        if name in EXPECTED:
            x=r["expected_repairs"][name]
            require(inherited==x["old_freeze"] and git("rev-parse",inherited+":"+path)==x["old_blob"],"old expected "+name)
            require(git("rev-parse",FREEZE+":"+path)==git("rev-parse","HEAD:"+path)==x["new_blob"],"new expected "+name)
            check_expected(name,git("show",inherited+":"+path),git("show",FREEZE+":"+path))
        else:
            require(git("rev-parse","HEAD:"+path)==git("rev-parse",inherited+":"+path),"unapproved expected "+name)
    require({q.stem for q in (HERE/"expected").glob("*.lean")}==set(cand["expected_type_sources"]),"expected inventory")
    for path in REPAIRS|EXPECTED_PATHS|METADATA:
        require(git("ls-tree","HEAD","--",path).startswith("100644 blob "),"mode "+path)
    require(read("M15_M22_INTAKE.json")["file_blobs"][INTAKE_PATH]==INTAKE_OLD,"M21 historical intake")
    require(git("rev-parse",PARENT+":"+INTAKE_PATH)==INTAKE_OLD and git("rev-parse","HEAD:"+INTAKE_PATH)==INTAKE_NEW,"M21 exact replacement")
    lock,reg,ext=(read(n) for n in ("SOURCE_LOCK.json","CONTRACTS.json","RESEARCH_EXTENSION_CONTRACTS.json"))
    require(reg["claim"]==lock["claim"]==ext["claim"]=="RH_OPEN","claim firewall")
    require(len(reg["units"])==186 and len({u["contract_id"] for u in reg["units"]})==155,"registry")
    require(all(u["proof_status"] in {"NOT_COMPILED","OPEN","BLOCKED","NOT_CHECKED"} and u["proof_digest"] is None for u in reg["units"]),"proof status")
    roots=cand["units"]+cand["partial_receivers"]+cand["helper_checks"]+ext["roots"]
    require(all(x["proof_authority"] is False for x in roots),"root authority")
    for scope,count in SCOPE_COUNTS.items():
        epoch,sc=scope.split("/")
        require(sum(x["epoch"]==epoch and x.get("replay_scope","original")==sc for x in roots)==count,"denominator "+scope)
    targets=[u for u in reg["units"] if u["implementation_status"]=="TARGET_DEFINITION_SOURCE_WRITTEN_UNELABORATED" and "/Native/" not in (u["target_definition_file"] or "")]
    require(len(targets)==22,"definition denominator")
    old=set(read("ADDED_PATHS.json")); m36=set(read("M36_REPAIRS.json")["metadata_paths"]); m37=set(prior["metadata_paths"])
    require(len(old)==245 and len(m36)==7 and len(m37)==8 and REPAIRS|EXPECTED_PATHS<=old,"prior inventory")
    check_delta(git("diff","--name-status","--no-renames",lock["base_commit"],"HEAD"),"A",old|m36|m37|METADATA)
    require(all(git("rev-parse",lock["base_commit"]+":"+q)==git("rev-parse","HEAD:"+q)==h for q,h in lock["reference_blobs"].items()),"original anchor blobs")
    print(json.dumps({"status":"M39_EXACT_SUCCESSOR_SOURCE_PASS","head":git("rev-parse","HEAD"),
      "tree":git("rev-parse","HEAD^{tree}"),"parent":PARENT,"freeze":FREEZE,"repair":PATCH,
      "expected_repairs":len(EXPECTED),"changed_lean":len(REPAIRS),"metadata":len(METADATA),
      "scope_counts":SCOPE_COUNTS,"target_definitions":22,"units":186,"proof_authority":False},sort_keys=True))
if __name__=="__main__":main()
