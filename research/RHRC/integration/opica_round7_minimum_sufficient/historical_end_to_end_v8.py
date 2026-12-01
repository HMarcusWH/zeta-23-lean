"""Native historical-system benchmark adapter; no current graph or proof transport."""
from __future__ import annotations
import argparse, os, resource, shutil, subprocess, sys, time
from pathlib import Path
from .historical_retrieval_v4 import PINS
from .policy import OPEN,read
from ..opica_round7_unified_compression.common import REPO,HERE as BASE,git,loads,load,require,digest,sha,write,safe_output
from ..opica_round7_unified_compression.transport import verify,seal
from ..opica_round7_unified_compression.compiler_export import run
from ..opica_round7_unified_compression.resource_guard import remaining

REGISTRY="research/RHRC/integration/opica_round7_unified_compression/TARGETS.json"
OLD_PUBLIC="research/RHRC/integration/opica_composition/PUBLIC_TARGETS.json"
OLD_NEXT="research/RHRC/integration/opica_next_acceptance/NEXT_TARGETS.json"
SCOPE="HISTORICAL_PINNED_NATIVE_END_TO_END"
def target_policy(tid):
    p=read("BENCHMARK_POLICY.json")
    require(tid in p["calibration"]+p["held_out"],"unreviewed historical benchmark goal")
    return next(t for t in load(BASE/"TARGETS.json")["targets"] if t["id"]==tid)
def registry(system):
    require(system in PINS,"unknown historical system")
    ref,tree,_=PINS[system]
    require(git("rev-parse",ref+"^{tree}").decode().strip()==tree,"historical benchmark source differs")
    paths=[OLD_PUBLIC,OLD_NEXT] if system=="PINNED_HISTORICAL_OPICA" else [REGISTRY]
    docs={p:loads(git("show",ref+":"+p)) for p in paths}
    blobs={p:git("rev-parse",ref+":"+p).decode().strip() for p in paths}
    if system=="PINNED_HISTORICAL_OPICA":
        public=docs[OLD_PUBLIC]
        rows=[*public["calibration"],*public.get("open",[]),*public.get("open_research",[]),*public.get("intermediate",[]),*docs[OLD_NEXT]["targets"]]
    else:rows=docs[REGISTRY]["targets"]
    return {"system":system,"head":ref,"tree":tree,"registry_blobs":blobs,"rows":rows}
def capability(system,tid):
    r=registry(system);t=target_policy(tid)
    if system=="PINNED_HISTORICAL_OPICA":
        matched=[x for x in r["rows"] if x.get("declaration")==t["root"] and x.get("target_kind","type")==t.get("kind","type")]
        status="NOT_REGISTERED_IN_PINNED_HISTORICAL_EVALUATOR" if not matched else "REQUIRES_HISTORICAL_NATIVE_TARGET_ADAPTER"
    else:
        matched=[x for x in r["rows"] if x["id"]==tid]
        status="EXACT_POLICY_REQUIRES_NATIVE_COMPILER_REPLAY" if matched==[t] else "HISTORICAL_TARGET_POLICY_DIFFERS"
    return {k:v for k,v in r.items() if k!="rows"}|{"target":t,"matched":matched,"registry_sha256":digest(r["rows"]),
            "status":status,"authority":"REGISTRY_CAPABILITY_ONLY_NOT_A_MATHEMATICAL_NEGATIVE","claims":OPEN}

# This child imports only historical checkout code. The current benchmark supplies an exact
# proposition hash and independent holdout boundary, never a current theorem menu.
CHILD=r'''
import json,os,resource,sys,time,shutil
from pathlib import Path
root,stage,stage_receipt,products,lanes,out,scratch,tid,expected,holdout_json,cache= sys.argv[1:]
root=Path(root);sys.path.insert(0,str(root))
from research.RHRC.integration.opica_round7_unified_compression import common as c,transport as tr
from research.RHRC.integration.opica_round7_unified_compression import campaign,prepare_worker,research_controller,alternate,qualification_audit,journal_adapter,stage_overlay
from research.RHRC.integration.opica_round7_unified_compression.dependency_graph import Graph
stage=Path(stage);stage_receipt=Path(stage_receipt);products=Path(products);lanes=Path(lanes);out=Path(out);scratch=Path(scratch)
c.require(c.REPO.resolve()==root.resolve(),"historical import root differs")
ident=c.identity();tr.verify(products);ep=c.load(products/"EPOCH_MANIFEST.json")
c.require(all(ep[k]==v for k,v in ident.items()) and ep["package_lock_sha256"]==c.sha(stage/"lake-manifest.json"),
          "historical compiler source or package lock differs")
import subprocess
# The historical graph reader checks its producer epoch; the enclosing receipt
# separately binds the current benchmark consumer.
os.environ["GITHUB_RUN_ID"]=str(ep["run"]);os.environ["GITHUB_RUN_ATTEMPT"]=str(ep["attempt"])
actual_compiler=subprocess.check_output(["lake","env","lean","--version"],cwd=stage,text=True).strip()
c.require(actual_compiler==ep["compiler"] and ep["effective_source_digest"]==c.digest(c.load(stage_receipt)["files"]),"historical effective compiler differs")
stage_overlay.verify(stage,stage_receipt.parent)
c.require(c.load(products/"SOURCE_COVERAGE.json")["complete_graph"] is True,"historical complete compiler graph not available")
# Rebuild the graph from historical raw compiler lane evidence, not from current inputs.
ind=out/"independent-graph.sqlite";g=Graph(ind)
try:
    e,inv,parts=campaign.load_lanes(lanes,g)
    c.require(e==ep and set(parts)=={"roots","propositions","0","1","2","3"} and all(x["complete"] for x in parts.values()),
              "historical raw compiler lane population differs")
    fp=tr.graph_fingerprint(g)
    c.require(fp==c.load(products/"GRAPH_FINGERPRINT.json")["sha256"],"historical independent graph differs")
    plan=[x for x in c.load(products/"CAMPAIGN_RESULTS.json") if x["id"]==tid]
    c.require(len(plan)==1 and "frozen" in plan[0],"historical frozen target missing")
    plan=plan[0];f=plan["frozen"];spec=f["target"]
    # Independently reproduce the actual historical search before timing its native replay.
    contacts,frontier,plans=campaign.discover(g,ep,{tid})
    c.require(plans==[plan],"historical discovery replay differs")
    type_hash=spec["expected_type_hash"];c.require(type_hash==expected,"historical exact proposition differs")
    denied=set(json.loads(holdout_json));available=set(spec["allowed_constants"].values())
    bad=g.reverse(denied)&available
    c.require(not bad,"historical menu does not satisfy independently frozen holdout boundary")
    c.require(denied<=set(spec["forbidden_constants"]),"historical kernel deny policy lacks heldout roots")
finally:
    g.db.close();ind.unlink(missing_ok=True)
g=Graph(products/"graph.sqlite",existing=True)
try:c.require(tr.graph_fingerprint(g)==fp,"historical product database differs")
finally:g.db.close()
build=stage/".lake/build";before=build.is_dir()
c.require(before==(cache=="WARM"),"historical cold/warm project cache state differs")
start=time.monotonic()
prepare_worker.prepare(stage,products,out/"prepare",tid)
scratch.mkdir()
executions=out/"executions";executions.mkdir()
research_controller.run(stage,stage_receipt,products,executions/tid,scratch,tid)
alternate.qualify(stage,products,executions,out/"alternate",specialized=False)
raw=journal_adapter.verify_execution(executions/tid,ep)
audit=qualification_audit.reconcile(products,executions,[out/"alternate"],specialized=False)
c.require(not audit["errors"] and audit["received_lanes"]==[tid],"historical independent proof reconciliation differs")
positive={x["record"]["candidate"] for x in audit["records"]}
stock={"STOCK_REPLAY_COMPRESSED_CANDIDATE","STOCK_REPLAY_NO_COMPRESSION","STOCK_REPLAY_NEW_CONDITIONAL","STOCK_REPLAY_NEW_PROPOSITION","STOCK_REPLAY_ALTERNATIVE_TERMINAL"}
complete=bool(raw["outcomes"]) and all(x["status"] in {"NO_MATCH_IN_GRAMMAR","SCOPED_APPLICATION_REJECTED"} or
    x["status"] in stock and x["candidate"] in positive for x in raw["outcomes"])
stage_overlay.verify(stage,stage_receipt.parent)
c.write(out/"HISTORICAL_NATIVE_AUDIT.json",{"historical_epoch":ep,"target":tid,"type_sha256":type_hash,
    "freeze_sha256":plan["freeze_sha256"],"graph_sha256":fp,"source_products_sha256":c.sha(products/"TRANSPORT_MANIFEST.json"),
    "execution":raw,"independent_qualification":audit,"complete":complete,
    "elapsed_ms":int((time.monotonic()-start)*1000),"build_present_before":before,"build_present_after":build.is_dir(),
    "peak_rss_bytes":1024*max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),
    "rss_scope":"LINUX_MAX_INDIVIDUAL_PROCESS","claims":{"RH":"OPEN","C1":"OPEN","Step4":"OPEN"}})
'''
def prepare_native(system,checkout,stage,receipt,out,history):
    """Run the pinned historical exporter and discovery, not current compiler code.

    Stage and receipt must already come from the pinned native stage action and
    its exact historical overlay. This deliberately does not install packages
    or silently substitute the consumer's toolchain.
    """
    require(system in {"V9","V10"},"historical native exporter not available for this registered system")
    ref,tree,_=PINS[system]
    require(git("rev-parse","HEAD",repo=checkout).decode().strip()==ref and
            git("rev-parse","HEAD^{tree}",repo=checkout).decode().strip()==tree and
            not git("status","--porcelain","--untracked-files=all",repo=checkout),"historical checkout not exact and clean")
    out=safe_output(out);lanes=out/"lanes";lanes.mkdir();checkout=checkout.resolve()
    stage=stage.resolve();receipt=receipt.resolve();history=history.resolve()
    module="research.RHRC.integration.opica_round7_unified_compression"
    def command(name,*args):
        return [sys.executable,"-B","-m",module+"."+name,*map(str,args)]
    require(run(checkout,command("stage_overlay","verify",stage,receipt.parent),out/"historical-overlay-verify.log",600)==0,
            "historical staged source verification failed")
    for lane in ("roots","propositions","0","1","2","3"):
        budget=remaining(17400);require(budget>300,"historical compiler preparation budget exhausted")
        require(run(checkout,command("compiler_export",stage,receipt,lanes/lane,lane),out/("export-"+lane+".log"),budget)==0,
                "historical compiler export blocked: "+lane)
    require(run(checkout,command("campaign",lanes,out/"products",history,"--scope","full"),out/"historical-discovery.log",remaining(17400))==0,
            "historical native discovery failed")
    verify(out/"products");coverage=load(out/"products/SOURCE_COVERAGE.json")
    require(coverage["complete_graph"] is True,"historical native graph incomplete")
    write(out/"HISTORICAL_PREPARATION.json",{"schema":"OPICA_MSM_HISTORICAL_PREPARATION_V1","system":system,"head":ref,"tree":tree,
        "epoch":load(out/"products/EPOCH_MANIFEST.json"),"products_sha256":sha(out/"products/TRANSPORT_MANIFEST.json"),
        "status":"PREPARED_HISTORICAL_NATIVE_GRAPH_ONLY","claims":OPEN})
    seal(out)

def native_trial(system,tid,checkout,stage,receipt,products,lanes,out,expected_type,cache,rep):
    cap=capability(system,tid);out=safe_output(out)
    require(cache in {"COLD","WARM"} and type(rep)is int and 1<=rep<=3,"invalid historical trial key")
    require(isinstance(expected_type,str) and len(expected_type)==64 and all(c in "0123456789abcdef" for c in expected_type),"missing current exact target type")
    row={"schema":"OPICA_MSM_HISTORICAL_NATIVE_TRIAL_V1","scope":SCOPE,"capability":cap,"target":tid,"system":system,
         "cache":cache,"rep":rep,"current_type_sha256":expected_type,"status":"BLOCKED","claims":OPEN}
    try:
        if cap["status"]=="NOT_REGISTERED_IN_PINNED_HISTORICAL_EVALUATOR":
            row["status"]="VERIFIED_REGISTERED_INTERFACE_NONCOMPARABLE";return row
        require(system in {"V9","V10"} and cap["status"]=="EXACT_POLICY_REQUIRES_NATIVE_COMPILER_REPLAY","historical target interface is not comparable")
        require(git("rev-parse","HEAD",repo=checkout).decode().strip()==cap["head"] and
                git("rev-parse","HEAD^{tree}",repo=checkout).decode().strip()==cap["tree"] and
                not git("status","--porcelain","--untracked-files=all",repo=checkout),"historical checkout not exact and clean")
        holdout=read("BENCHMARK_POLICY.json")["held_out"]
        denied=sorted({target_policy(x)["root"] for x in holdout}) if tid in holdout else []
        if cache=="WARM":
            prior=out.parent/(str(rep)+"-COLD")
            verify(prior);r=load(prior/"HISTORICAL_TRIAL.json")
            require(r["system"]==system and r["target"]==tid and r["rep"]==rep and r["current_type_sha256"]==expected_type
                    and r.get("audit",{}).get("build_present_after") is True,"historical warm trial lacks exact cold predecessor")
            row["cold_predecessor_sha256"]=sha(prior/"TRANSPORT_MANIFEST.json")
        budget=remaining(15000);require(budget>300,"historical native trial deadline")
        child=out/"native";child.mkdir()
        import json
        rc=run(checkout,[sys.executable,"-I","-B","-c",CHILD,str(checkout.resolve()),str(stage.resolve()),str(receipt.resolve()),
            str(products.resolve()),str(lanes.resolve()),str(child.resolve()),str((out/"scratch").resolve()),tid,expected_type,json.dumps(denied),cache],
            out/"native-trial.log",budget)
        require(rc==0,"historical native worker failed; inspect retained log")
        a=load(child/"HISTORICAL_NATIVE_AUDIT.json")
        require(a["historical_epoch"]["head"]==cap["head"] and a["historical_epoch"]["tree"]==cap["tree"]
                and a["type_sha256"]==expected_type and a["target"]==tid,"historical result identity differs")
        row["audit"]=a;row["status"]="COMPLETE_NATIVE_BOUNDED_EXECUTION" if a["complete"] else "PARTIAL_NATIVE_EXECUTION"
        return row
    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:
        row["reason"]=str(exc)[:1500];return row
    finally:
        write(out/"HISTORICAL_TRIAL.json",row);seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser();sub=a.add_subparsers(dest="mode",required=True)
    c=sub.add_parser("catalog");c.add_argument("out",type=Path)
    prep=sub.add_parser("prepare");prep.add_argument("system",choices=["V9","V10"])
    for n in ("checkout","stage","receipt","out","history"):prep.add_argument(n,type=Path)
    pair=sub.add_parser("pair");pair.add_argument("system",choices=sorted(PINS));pair.add_argument("target")
    for n in ("checkout","stage","receipt","products","lanes","out"):pair.add_argument(n,type=Path)
    pair.add_argument("expected_type");pair.add_argument("rep",type=int)
    t=sub.add_parser("trial");t.add_argument("system",choices=sorted(PINS));t.add_argument("target")
    for n in ("checkout","stage","receipt","products","lanes","out"):t.add_argument(n,type=Path)
    t.add_argument("expected_type");t.add_argument("cache",choices=["COLD","WARM"]);t.add_argument("rep",type=int)
    x=a.parse_args()
    if x.mode=="catalog":
        p=read("BENCHMARK_POLICY.json");write(x.out,{"records":[capability(s,t) for s in sorted(PINS) for t in p["calibration"]+p["held_out"]],"claims":OPEN})
    elif x.mode=="prepare":prepare_native(x.system,x.checkout,x.stage,x.receipt,x.out,x.history)
    elif x.mode=="pair":
        root=safe_output(x.out);rows=[]
        cap=capability(x.system,x.target)
        if cap["status"]=="EXACT_POLICY_REQUIRES_NATIVE_COMPILER_REPLAY":
            require(x.stage.is_dir() and x.receipt.is_file() and not x.stage.resolve().is_relative_to(REPO) and
                    not x.stage.resolve().is_relative_to(x.checkout.resolve()) and
                    git("rev-parse","HEAD",repo=x.checkout).decode().strip()==cap["head"] and
                    git("rev-parse","HEAD^{tree}",repo=x.checkout).decode().strip()==cap["tree"],"historical pair stage or checkout differs")
            build=x.stage/".lake/build"
            require(not build.is_symlink() and build.resolve().is_relative_to(x.stage.resolve()),"unsafe historical project build path")
            if build.exists():shutil.rmtree(build)
        for cache in ("COLD","WARM"):
            rows.append(native_trial(x.system,x.target,x.checkout,x.stage,x.receipt,x.products,x.lanes,root/(str(x.rep)+"-"+cache),x.expected_type,cache,x.rep))
        write(root/"HISTORICAL_NATIVE_PAIR.json",{"records":rows,"comparison_scope":SCOPE,"claims":OPEN});seal(root)
    else:native_trial(x.system,x.target,x.checkout,x.stage,x.receipt,x.products,x.lanes,x.out,x.expected_type,x.cache,x.rep)
