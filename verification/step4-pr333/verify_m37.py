"""Verify the M37 exact change set. Historical M29/M36 gates run at their own heads."""
import json,pathlib,subprocess
from m37_policy import *
HERE=pathlib.Path(__file__).resolve().parent
REPO=HERE.parent.parent
def git(*args):
    return subprocess.check_output(["git","-C",str(REPO),*args],text=True).rstrip("\n")
def read(name): return json.loads((HERE/name).read_text())

def main():
    r=read("M37_REPAIRS.json"); validate_ledger(r)
    require(git("rev-parse",PATCH+"^{tree}")==PATCH_TREE,"source tree")
    for a,b in [(PARENT,FREEZE),(FREEZE,PATCH),(PATCH,"HEAD")]:
        require(git("rev-list","--parents","-n","1",b).split()[1:]==[a],"successor ancestry")
    check_delta(git("diff","--name-status","--no-renames",PARENT,FREEZE),"M",EXPECTED_PATHS)
    check_delta(git("diff","--name-status","--no-renames",FREEZE,PATCH),"M",REPAIRS)
    check_delta(git("diff","--name-status","--no-renames",PATCH,"HEAD"),"A",METADATA)
    for path,x in r["changed_sources"].items():
        require(git("rev-parse",PARENT+":"+path)==git("rev-parse",FREEZE+":"+path)==x["old_blob"],"old source "+path)
        require(git("rev-parse",PATCH+":"+path)==git("rev-parse","HEAD:"+path)==x["new_blob"],"new source "+path)
        check_source(path,git("show",PARENT+":"+path),git("show",PATCH+":"+path))
    cand=read("CANDIDATES.json")
    for name,old in cand["expected_type_sources"].items():
        path=PREFIX+"expected/"+name+".lean"
        require(git("rev-parse",old+":"+path)==git("rev-parse",PARENT+":"+path),"historical expected "+name)
        if name in EXPECTED:
            x=r["expected_repairs"][name]
            require(old==x["old_freeze"] and git("rev-parse",old+":"+path)==x["old_blob"],"old freeze "+name)
            require(git("rev-parse",FREEZE+":"+path)==git("rev-parse","HEAD:"+path)==x["new_blob"],"new freeze "+name)
            check_lexical(git("show",old+":"+path),git("show",FREEZE+":"+path))
        else:
            require(git("rev-parse","HEAD:"+path)==git("rev-parse",old+":"+path),"unapproved expected "+name)
    require({q.stem for q in (HERE/"expected").glob("*.lean")}==set(cand["expected_type_sources"]),"expected inventory")
    for path in REPAIRS|EXPECTED_PATHS|METADATA:
        require(git("ls-tree","HEAD","--",path).startswith("100644 blob "),"mode "+path)
    # This proves the historical registries, tools and all other prior source files remain unchanged.
    lock,reg,ext=(read(n) for n in ("SOURCE_LOCK.json","CONTRACTS.json","RESEARCH_EXTENSION_CONTRACTS.json"))
    require(reg["claim"]==lock["claim"]==ext["claim"]=="RH_OPEN","claim firewall")
    require(len(reg["units"])==186 and len({u["contract_id"] for u in reg["units"]})==155,"contract inventory")
    require(all(u["proof_status"] in {"NOT_COMPILED","OPEN","BLOCKED","NOT_CHECKED"} and u["proof_digest"] is None for u in reg["units"]),"proof status")
    roots=cand["units"]+cand["partial_receivers"]+cand["helper_checks"]+ext["roots"]
    require(all(x["proof_authority"] is False for x in roots),"root authority")
    for scope,count in SCOPE_COUNTS.items():
        epoch,sc=scope.split("/")
        require(sum(x["epoch"]==epoch and x.get("replay_scope","original")==sc for x in roots)==count,"replay denominator "+scope)
    targets=[u for u in reg["units"] if u["implementation_status"]=="TARGET_DEFINITION_SOURCE_WRITTEN_UNELABORATED" and "/Native/" in (u["target_definition_file"] or "")]
    require(len(targets)==5,"native definition denominator")
    old=set(read("ADDED_PATHS.json"))
    prior=set(read("M36_REPAIRS.json")["metadata_paths"])
    require(len(old)==245 and len(prior)==7 and REPAIRS|EXPECTED_PATHS<=old,"prior inventory")
    check_delta(git("diff","--name-status","--no-renames",lock["base_commit"],"HEAD"),"A",old|prior|METADATA)
    require(all(git("rev-parse",lock["base_commit"]+":"+q)==git("rev-parse","HEAD:"+q)==h for q,h in lock["reference_blobs"].items()),"original anchor blobs")
    print(json.dumps({"status":"M37_EXACT_SUCCESSOR_SOURCE_PASS","head":git("rev-parse","HEAD"),"tree":git("rev-parse","HEAD^{tree}"),"parent_m36":PARENT,"lexical_freeze":FREEZE,"repair_commit":PATCH,"expected_whitespace_repairs":len(EXPECTED),"changed_lean":len(REPAIRS),"new_metadata":len(METADATA),"scope_counts":SCOPE_COUNTS,"target_definitions":5,"units":186,"proof_authority":False},sort_keys=True))
if __name__=="__main__": main()
