"""Initial replay of exact expected statements, stock Lean, and axiom checks.

This does not implement the final dependency or alternate-kernel gates.
Failures are recorded as failures; a successful replay is provisional.
"""
import hashlib,json,os,pathlib,re,subprocess,sys
from intake_gate import NEW_SCOPES, challenge as exact_type_challenge, permitted as intake_permitted
from m39_policy import PARENT, FREEZE, PATCH, EXPECTED, SCOPE_COUNTS, parse_axiom_report
HERE=pathlib.Path(__file__).resolve().parent
REPO=HERE.parent.parent
epoch,stage_arg,out_arg,mode=sys.argv[1:]
stage=pathlib.Path(stage_arg).resolve()
out=pathlib.Path(out_arg).resolve()
def require(ok,msg):
    if not ok: raise ValueError(msg)
def read(name): return json.loads((HERE/name).read_text())
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def git(*args): return subprocess.check_output(["git","-C",str(REPO),*args])
def logrun(args,name):
    p=out/(name+".log")
    with p.open("wb") as f:
        proc=subprocess.run(args,cwd=stage,stdout=f,stderr=subprocess.STDOUT)
    if proc.returncode:
        print("FAILED",name,p.read_text(errors="replace")[-6000:],flush=True)
    return proc.returncode==0
def module(path): return path.removesuffix(".lean").replace("/",".")
def modulepath(mod): return mod.replace(".","/")+".lean"
c=read("CANDIDATES.json")
reg=read("CONTRACTS.json")
lock=read("SOURCE_LOCK.json")
added=set(read("ADDED_PATHS.json"))
extension=read("RESEARCH_EXTENSION_CONTRACTS.json")
scope=os.environ.get("STEP4_REPLAY_SCOPE","original")
purpose=os.environ.get("STEP4_REPLAY_PURPOSE","stock")
scope_key=epoch+"/"+scope
require(scope_key in SCOPE_COUNTS and purpose=="stock","M39 compact stock scopes only")
require(scope not in NEW_SCOPES or epoch=="compact","M24-M26 compact epoch only")
require(purpose in {"stock","independent-repeat"},"invalid replay purpose")
require(scope=="original" or epoch in {"generic","compact"},"continuation epoch")
require(scope!="continuation-attributed" or epoch=="compact","attributed epoch")
intake=read("M15_M22_INTAKE.json")
intake27=read("M24_M26_INTAKE.json")
roots=[r for r in c["units"]+c["partial_receivers"]+c["helper_checks"]+extension["roots"]
       if r["epoch"]==epoch and r.get("replay_scope","original")==scope]
require(len(roots)==SCOPE_COUNTS[scope_key],"M39 exact replay population")
# Local replay-only source map; original registry remains byte-identical.
for name in EXPECTED:
    c["expected_type_sources"][name]=FREEZE
fragments=[r for r in intake["compile_only_fragments"] if r["root"] not in {x["root"] for x in roots}] if scope=="continuation" and epoch=="compact" else []
expected_files=sorted({r["expected"].split(".")[1]+"Expected" for r in roots})
def expected_path(name): return "Step4PR333Expected/"+name+".lean"
def target_epoch(u):
    p=u["target_definition_file"] or ""
    return "native" if "/Native/" in p else "compact"
targets=[u for u in reg["units"] if scope=="original" and u["implementation_status"]=="TARGET_DEFINITION_SOURCE_WRITTEN_UNELABORATED" and target_epoch(u)==epoch]
require(len(targets)==(22 if scope=="original" else 0),"M39 definition denominator")
require(not fragments,"unexpected legacy fragment population")
all_new={p for p in added if p.endswith(".lean") and not p.startswith("verification/")}
CALIBRATION_FILE = "Zeta23/Step4Compression/Weighted/S2/Calibration.lean"
def permitted(path):
    return ((epoch=="calibration" or path!=CALIBRATION_FILE) and
            intake_permitted(path,scope,intake27))
def stage_sources():
    return {p for p in all_new if permitted(p)}
def tracked_inventory():
    # Ignore build/package outputs and Git metadata, not source modules.
    return {p.relative_to(stage).as_posix():sha(p) for p in stage.rglob("*.lean")
            if ".lake" not in p.relative_to(stage).parts}
def prepare():
    if epoch in {"compact","calibration"}:
        for path in sorted(stage_sources()):
            dest=stage/path
            require(not dest.exists(),"overwrites staged parent: "+path)
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(git("show","HEAD:"+path))
    for name in expected_files:
        dest=stage/expected_path(name)
        require(not dest.exists(),"overwrites expected source")
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(git("show",c["expected_type_sources"][name]+":verification/step4-pr333/expected/"+name+".lean"))
    expected=lock["compact" if epoch in {"compact","calibration"} else "host"]
    require((stage/"lean-toolchain").read_text().strip()==expected["lean"],"compiler epoch")
    manifest=json.loads((stage/"lake-manifest.json").read_text())
    require([p["rev"] for p in manifest["packages"] if p["name"]=="mathlib"]==[expected["mathlib"]],"mathlib epoch")
    (out/"stage-inventory.json").write_text(json.dumps(tracked_inventory(),sort_keys=True))
def replay():
    original=json.loads((out/"stage-inventory.json").read_text())
    require(tracked_inventory()==original,"stage mutated before compile")
    require(logrun(["lean","--version"],"lean-version"),"Lean unavailable")
    # New modules are compiled manually. Inherited imports use the pinned lake build.
    # This includes the inherited types used in independent expected statements.
    finished={}
    def compile_one(path):
        if path in finished: return finished[path]
        require(permitted(path),"scope-excluded module: "+path)
        f=stage/path
        require(f.is_file(),"missing source "+path)
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",f.read_text(),re.M)
        for mod in imports:
            dep=modulepath(mod)
            require(permitted(dep),"scope-excluded dependency: "+dep)
            if dep in all_new or dep.startswith("Step4PR333Expected/"):
                if not compile_one(dep):
                    finished[path]=False
                    return False
            elif not mod.startswith(("Mathlib","Lean","Std","Init")):
                key="@"+mod
                if key not in finished:
                    finished[key]=logrun(["lake","build",mod],"dependency-"+mod)
                if not finished[key]:
                    finished[path]=False
                    return False
        obj=stage/".lake/build/lib/lean"/pathlib.Path(path).with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        ok=logrun(["lake","env","lean","-o",str(obj),path],"module-"+module(path))
        finished[path]=ok
        return ok
    expected_status={name:compile_one(expected_path(name)) for name in expected_files}
    results=[]
    for r in roots:
        name=r["expected"].split(".")[1]+"Expected"
        status="BLOCKED_EXPECTED_TYPE"
        candidate_ok=compile_one(r["file"])
        if expected_status[name]:
            status="FAILED_CANDIDATE_BUILD"
            if (candidate_ok if candidate_ok is not None else compile_one(r["file"])):
                # Exact inhabitation check against separately authored expected Prop.
                check=out/("check-"+r["root"]+".lean")
                check.write_text("import Lean\n"+
                                 "import "+module(expected_path(name))+"\nimport "+module(r["file"])+"\n"
                                 +"set_option pp.universes true\n"
                                 +"#check @"+r["root"]+"\n"
                                 +"example : "+r["expected"]+" := @"+r["root"]+"\n"
                                 +exact_type_challenge(r["root"],r["expected"])
                                 +"set_option pp.universes false\n#print axioms "+r["root"]+"\n")
                label="check-"+r["root"]
                status="FAILED_EXPECTED_OR_AXIOM"
                if logrun(["lake","env","lean",str(check)],label):
                    txt=(out/(label+".log")).read_text()
                    ax=parse_axiom_report(r["root"],txt)
                    exact_marker=txt.count("STEP4_M27_EXACT_TYPE_PASS")==1
                    if exact_marker and ax is not None:
                        status="STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL"
        results.append({"unit":r.get("unit_id"),"extension_id":r.get("extension_id"),"scope":r.get("scope"),"label":r.get("label"),"root":r["root"],"owner":r["owner"],"contract_match":r["status"]=="CANDIDATE_UNCOMPILED","status":status,"proof_authority":False})
        results[-1].update({"expected_name":r["expected"],"expected_source_commit":c["expected_type_sources"][name],
            "expected_build":expected_status[name],"candidate_build":candidate_ok,
            "candidate_source_blob":git("rev-parse","HEAD:"+r["file"]).decode().strip(),
            "exact_type_check":"PASS_PROVISIONAL" if status=="STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL" else "NOT_QUALIFIED"})
    fragment_results=[]
    for r in fragments:
        status="FAILED_FRAGMENT_MODULE"
        if compile_one(r["file"]):
            check=out/("fragment-"+r["root"]+".lean")
            check.write_text("import "+module(r["file"])+"\n#check @"+r["root"]+"\n#print axioms "+r["root"]+"\n")
            status="FAILED_FRAGMENT_AXIOM_OR_NAME"
            if logrun(["lake","env","lean",str(check)],check.stem):
                txt=(out/(check.stem+".log")).read_text()
                match=re.search(r"depends on axioms:\s*\[([^\]]*)\]",txt)
                ax=set(a.strip() for a in match.group(1).split(",") if a.strip()) if match else set()
                if (match or "does not depend on any axioms" in txt) and ax<={"propext","Classical.choice","Quot.sound"}:
                    status="FRAGMENT_COMPILE_AXIOM_PASS_TYPE_PENDING"
        fragment_results.append({"root":r["root"],"status":status,"proof_authority":False})
    target_results=[]
    for u in targets:
        p=u["target_definition_file"]
        status="FAILED_DEFINITION_BUILD"
        if compile_one(p):
            check=out/("definition-"+u["unit_id"].replace(":","_")+".lean")
            check.write_text("import "+module(p)+"\n#check @"+u["target_definition"]+"\n")
            if logrun(["lake","env","lean",str(check)],check.stem):
                status="DEFINITION_ELABORATED_NOT_PROOF"
        target_results.append({"unit":u["unit_id"],"status":status})
    require(tracked_inventory()==original,"stage mutated after compile")
    report={"head":git("rev-parse","HEAD").decode().strip(),"tree":git("rev-parse","HEAD^{tree}").decode().strip(),"epoch":epoch,
            "scope":scope,"purpose":purpose,"independence":"FRESH_REPEAT_ONLY_NOT_INDEPENDENT_QUALIFICATION" if purpose=="independent-repeat" else "STOCK_PROVISIONAL",
            "fragments":fragment_results,
            "expected_type_sources":{name:c["expected_type_sources"][name] for name in expected_files},
            "expected":expected_status,"roots":results,"definitions":target_results,
            "qualification":"HISTORICAL_CALIBRATION_ONLY" if epoch=="calibration" else ("ATTRIBUTED_RECONSTRUCTION_PROVISIONAL" if scope in {"continuation-attributed","continuation-intake-attributed"} else "PROVISIONAL_REPLAY_ONLY"),"dependency_closure":"PENDING",
            "alternate_kernel":"PENDING","proof_authority":False}
    report.update({"campaign":"M39_COMPACT_REPAIR","historical_m37":PARENT,"lexical_freeze":FREEZE,"repair_source":PATCH,"rigid_expected_type":True,"scope_denominator":SCOPE_COUNTS[scope_key],"qualification":"M39_ATTRIBUTED_STOCK_PROVISIONAL_ONLY" if scope=="continuation-attributed" else "M39_STOCK_PROVISIONAL_ONLY"})
    (out/"replay.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    for owner in sorted({r["owner"] for r in results}):
        scoped={**report,"owner":owner,"roots":[r for r in results if r["owner"]==owner],
                "definitions":[r for r in target_results if next(u["owner"] for u in reg["units"] if u["unit_id"]==r["unit"])==owner]}
        (out/("lane-"+owner+".json")).write_text(json.dumps(scoped,indent=2,sort_keys=True)+"\n")
    require(all(expected_status.values()) and all(r["status"]=="STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL" for r in results)
            and all(r["status"]=="DEFINITION_ELABORATED_NOT_PROOF" for r in target_results)
            and all(r["status"]=="FRAGMENT_COMPILE_AXIOM_PASS_TYPE_PENDING" for r in fragment_results),"replay incomplete")
out.mkdir(parents=True,exist_ok=True)
if mode=="prepare": prepare()
elif mode=="replay": replay()
else: raise ValueError("unknown mode")
