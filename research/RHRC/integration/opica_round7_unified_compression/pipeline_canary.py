"""Real production pipeline, with an isolated reviewed calibration population.
Runs the same compiler export, FFBBP, retrieval, worker, alternate, recursive
and harvest paths. The only alternate policy is a three-target fixture with
real native and arithmetic theorem donors. All receipts are CANARY ONLY.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import time
from .common import HERE,REPO,identity,load,require,safe_output,sha,digest,write
from .dependency_graph import Graph
from .compiler_export import batch,source_inventory
from .prepare_worker import prepare
from .campaign import discover,shared_core
from .transport import export_graph,reconstruct,seal,verify

def execute(stage,receipt,out):
    require(os.environ.get("R7_CANARY")=="1","explicit canary mode required")
    out=safe_output(out);stage=stage.resolve()
    temp=Path(os.environ["RUNNER_TEMP"])
    products=temp/"r7-products";executions=out/"executions";executions.mkdir()
    prepare(stage,temp/"unused",out/"worker-build","calibration")
    c=load(HERE/"CANARY_TARGETS.json")
    requested=[tuple(r) for r in c["fixture_roots"]]+[
        ("And.intro","Init.Prelude"),("isEmpty_iff_isVoid","Zeta23Arithmetic.Lib.General.LinearAlgebra.Base"),
        ("Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel.geometric_remainder","Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel")]
    modules=sorted({m for _,m in requested if m!="Init.Prelude"})
    b=batch(stage,out/"compiler",modules,requested,calibration=True,deadline=time.monotonic()+900)
    require(b["status"]=="COMPLETE","canary compiler export failed")
    products.mkdir();g=Graph(products/"graph.sqlite")
    try:
        g.add_edges(out/"compiler/edges.jsonl");g.add_types(out/"compiler/types.jsonl");g.add_failures(out/"compiler/type-failures.jsonl")
        r=load(receipt);epoch={**identity(),"scope":"PRODUCTION_CANARY_ONLY","run":os.environ["GITHUB_RUN_ID"],
            "attempt":os.environ["GITHUB_RUN_ATTEMPT"],"effective_source_digest":digest(r["files"]),
            "stage_receipt_sha256":sha(receipt),"compiler":subprocess.check_output(["lake","env","lean","--version"],cwd=stage,text=True).strip()}
        write(products/"EPOCH_MANIFEST.json",epoch)
        contact,frontier,plans=discover(g,epoch)
        require(len(plans)==3 and all(p["status"]=="DISCOVERY_RETRIEVAL_ONLY" and p["candidates"] for p in plans),"production retrieval canary failed")
        write(products/"CAMPAIGN_RESULTS.json",plans)
        write(products/"SOURCE_COVERAGE.json",{**g.coverage(),"complete_graph":False,"proposition_export_complete":False,"scope":"CANARY_ONLY"})
        write(products/"SHARED_CORE.json",{"roots":{},"proof_acceptance":False,"scope":"CANARY_ONLY"})
        write(products/"PREIMPORT_PROVENANCE.json",{"current":identity(),"scope":"CANARY_ONLY_NO_PROVENANCE_CLAIM"})
        write(products/"ROUND7_STATUS.json",{"historical_receipts":{"complete":False},"RH":"OPEN","scope":"CANARY_ONLY"})
        export_graph(g,products,epoch)
    finally:g.db.close()
    seal(products);verify(products);reconstruct(products,out/"independent.sqlite")
    from .checkpoint import continuation,recover
    prior=out/"checkpoint-input";prior.mkdir()
    shutil.copytree(out/"compiler",prior/"batch-00000")
    seal(prior/"batch-00000")
    record={"batch":"batch-00000",**b,"requested_roots":[list(r) for r in requested],
            "compiler_log_sha256":sha(prior/"batch-00000/compiler.log"),
            "transport_sha256":sha(prior/"batch-00000/TRANSPORT_MANIFEST.json")}
    write(prior/"receipt-00000.json",record);write(prior/"epoch.json",epoch)
    inv=source_inventory(stage);write(prior/"source-coverage.json",inv)
    restored=recover(continuation(prior,epoch,inv),out/"recovered-batch","batch-00000",b["modules"],requested)
    require(restored["products"]==b["products"],"real recovered compiler output differs")
    write(out/"CHECKPOINT_CANARY.json",{"status":"PASS_ACTUAL_SAME_ATTEMPT_REPARSE","products":restored["products"]})
    for plan in plans:
        target=plan["id"]
        command=["bash",str(REPO/"verification/opica-round7/isolated_worker.sh"),"campaign",str(stage),target]
        subprocess.run(command,cwd=REPO,check=True,timeout=1800)
        shutil.move(str(temp/"r7-execution"),executions/("round7-execution-"+target))
    # Real same-plan execution against a globally authorized slice.
    from .graph_capsule import authority,build,verify_capsule
    auth=temp/"r7-authority";auth.mkdir()
    authfile=auth/"GLOBAL_FREEZE.json"
    authority(products,out/"independent.sqlite",authfile)
    build(products,authfile,out/"capsules",0,1)
    target=plans[0]["id"];capsule=out/"capsules"/target
    verify_capsule(capsule,authfile,target)
    full=temp/"r7-full-products";products.rename(full)
    try:
        shutil.copytree(capsule,products)
        subprocess.run(["bash",str(REPO/"verification/opica-round7/isolated_worker.sh"),
                        "campaign",str(stage),target],cwd=REPO,check=True,timeout=1800)
        shutil.move(str(temp/"r7-execution"),out/"capsule-execution")
    finally:
        if products.is_dir():shutil.rmtree(products)
        full.rename(products)
    from .journal_adapter import verify_execution
    a=verify_execution(executions/("round7-execution-"+target),epoch)
    b=verify_execution(out/"capsule-execution",epoch)
    require(b["input_scope"]=="TARGET_CAPSULE","wrong capsule execution scope")
    first={r["candidate"]:r for r in a["outcomes"] if r["status"].startswith("STOCK_REPLAY")}
    second={r["candidate"]:r for r in b["outcomes"] if r["status"].startswith("STOCK_REPLAY")}
    shared=sorted(first.keys()&second.keys());require(bool(shared),"no common actual qualified plan")
    for key in shared:
        require(all(first[key][field]==second[key][field] for field in
            ("freeze_sha256","compiler_result_sha256","proof_expression_sha256","type_expression_sha256","closure","status")),
            "actual capsule and global proof identity differs")
    write(out/"CAPSULE_CANARY.json",{"status":"PASS_ACTUAL_STOCK_REPLAY_EQUIVALENCE","target":target,
        "common_candidates":shared,"projection":load(capsule/"CAPSULE.json"),"RH":"OPEN"})
    # A real alternate checker runs on the host selected by the existing workflow.
    from .alternate import qualify
    qualify(stage,products,executions,out/"alternate")
    from .harvest import harvest
    harvest(products,executions,out/"alternate",out/"morning")
    from .journal_adapter import verify_execution
    for folder in executions.iterdir():
        row=verify_execution(folder,epoch)
        require(any(r["status"]=="STOCK_REPLAY_COMPRESSED_CANDIDATE" for r in row["outcomes"]),"canary stock/consumer replay missing")
    q=load(out/"morning/QUALIFIED_COMPOSITIONS.json")["records"]
    require({r["target"] for r in q}=={p["id"] for p in plans} and all(r.get("fresh_stock_identity")=="PASS_EXACT" for r in q),"canary alternate qualification missing")
    gen=load(out/"alternate/generations/RECURSIVE_GENERATIONS.json")
    require(any(r.get("generation")==2 and r.get("status")=="PROVED_RECOMPOSED_COMPRESSED" and r.get("alternate_kernel")=="PASS"
                for r in gen["records"]),"canary two-generation provider reconstruction missing")
    verify(out/"morning")
    require(load(out/"morning/WORKFLOW_HARVEST.json")["recursive_research"]["qualified_recursive_compressions"]>=1,"recursive harvest failed to accept a valid parent chain")
    write(out/"PIPELINE_CANARY.json",{"schema":"OPICA_R7_PIPELINE_CANARY_V1",**identity(),"epoch":epoch,
          "status":"PASS_PRODUCTION_PIPELINE_CANARY_ONLY","targets":len(plans),"qualified":len(q),
          "two_generation_replay":True,"RH":"OPEN"})
    seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","receipt","out"):a.add_argument(n,type=Path)
    x=a.parse_args();execute(x.stage,x.receipt,x.out)
