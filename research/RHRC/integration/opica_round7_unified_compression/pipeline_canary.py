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

def compare_capsule_execution(full, projected, plan):
    require(full["lane"] == projected["lane"] == plan["id"] and full["epoch"] == projected["epoch"],
            "capsule execution source/lane differs")
    require(full["input_scope"] == "FULL_GRAPH" and projected["input_scope"] == "TARGET_CAPSULE",
            "wrong capsule execution scope")
    wanted = {r["action_id"] for r in plan["candidates"]}
    require(len(wanted) == len(plan["candidates"]) and wanted, "invalid canary menu denominator")
    def index(ex):
        by = {r["candidate"]: r for r in ex["outcomes"] if r.get("candidate")}
        require(len(by) == ex["attempts"] and len(by) == sum(bool(r.get("candidate")) for r in ex["outcomes"]),
                "capsule attempt denominator differs")
        require(wanted <= by.keys(), "frozen candidate not attempted")
        require(all(r["freeze_sha256"] == plan["freeze_sha256"] for r in by.values()), "frozen menu identity differs")
        require(not any(r["status"] in {"DEADLINE_OR_ATTEMPT_BUDGET", "RESOURCE_EXHAUSTED",
            "BLOCKED_INDEPENDENT_TYPE_FREEZE", "BLOCKED_INDEPENDENT_REPLAY", "CAPSULE_BOUNDARY_DEFERRED",
            "UNRESOLVED_OR_REJECTED"}
            for r in ex["outcomes"]), "incomplete canary execution")
        return by
    a, b = index(full), index(projected)
    require(a.keys() == b.keys(), "full and capsule candidate populations differ")
    fields = ("target","candidate","plan","freeze_sha256","status","producer_status","independent_status",
              "compiler_result_sha256","proof_expression_sha256","type_expression_sha256","closure","reason")
    for cid in a:
        require(all(a[cid].get(k) == b[cid].get(k) for k in fields),
                "full/capsule proof or disposition differs: " + cid)
    no_id = lambda ex: [r for r in ex["outcomes"] if not r.get("candidate")]
    require(no_id(full) == no_id(projected), "noncandidate dispositions differ")
    stock = sorted(cid for cid in a if a[cid]["status"].startswith("STOCK_REPLAY"))
    require(stock, "no actual matched stock replay")
    return {"frozen_candidates": len(wanted), "attempted_candidates": len(a),
            "candidate_ids": sorted(a), "stock_candidates": stock,
            "noncandidate_dispositions": no_id(full),
            "scope": "COMPLETE_FROZEN_AND_ATTEMPTED_POPULATION_NOT_EXHAUSTIVE_SEARCH"}

def execute(stage,receipt,out):
    require(os.environ.get("R7_CANARY")=="1","explicit canary mode required")
    out=safe_output(out);stage=stage.resolve()
    temp=Path(os.environ["RUNNER_TEMP"])
    products=temp/"r7-products";executions=out/"executions";executions.mkdir()
    prepare(stage,temp/"unused",out/"worker-build","calibration",import_timeout=14400,followup_reserve=6600)
    c=load(HERE/"CANARY_TARGETS.json");r=load(receipt)
    epoch={**identity(),"scope":"PRODUCTION_CANARY_ONLY","execution_contract":"OPICA_R8_EXECUTION_V1","run":os.environ["GITHUB_RUN_ID"],
        "attempt":os.environ["GITHUB_RUN_ATTEMPT"],"effective_source_digest":digest(r["files"]),
        "stage_receipt_sha256":sha(receipt),"compiler":subprocess.check_output(["lake","env","lean","--version"],cwd=stage,text=True).strip()}
    inv=source_inventory(stage);lanes=out/"compiler-lanes";lanes.mkdir()
    recovered_once=False
    for label,roots in c["compiler_partitions"].items():
        requested=[tuple(x) for x in roots];modules=sorted({m for _,m in requested if m!="Init.Prelude"})
        folder=lanes/label;folder.mkdir();work=folder/"batch-00000"
        b=batch(stage,work,modules,requested,calibration=True,deadline=time.monotonic()+900,
                support_names=["True.intro"] if label=="canary-0" else [])
        require(b["status"]=="COMPLETE","canary compiler export failed: "+label)
        seal(work)
        record={"batch":"batch-00000",**b,"requested_roots":[list(x) for x in requested],
             "compiler_log_sha256":sha(work/"compiler.log"),"transport_sha256":sha(work/"TRANSPORT_MANIFEST.json")}
        write(folder/"receipt-00000.json",record);write(folder/"epoch.json",epoch);write(folder/"source-coverage.json",inv)
        write(folder/"lane.json",{"schema":"OPICA_R7_COMPILER_LANE_V1","lane":label,"groups":4,
            "epoch":epoch,"batches":[record],"closure":None,"propositions":None,"complete":True,"proof_acceptance":False})
        if not recovered_once:
            from .checkpoint import continuation,recover
            restored=recover(continuation(folder,epoch,inv),out/"recovered-batch","batch-00000",b["modules"],requested)
            require(restored["products"]==b["products"],"real recovered compiler output differs")
            write(out/"CHECKPOINT_CANARY.json",{"status":"PASS_ACTUAL_SAME_ATTEMPT_REPARSE","products":restored["products"]})
            recovered_once=True
    from .compiler_export import proposition_export
    folder=lanes/"propositions";folder.mkdir()
    src=folder/"audit-tool";src.mkdir();obj=stage/".lake/build/lib/lean"
    props=proposition_export(stage,folder/"propositions",src,obj,set(c["proposition_modules"]))
    require(props["status"]=="COMPLETE","canary new proposition export failed")
    write(folder/"epoch.json",epoch);write(folder/"source-coverage.json",inv)
    write(folder/"lane.json",{"schema":"OPICA_R7_COMPILER_LANE_V1","lane":"propositions","groups":4,
        "epoch":epoch,"batches":[],"closure":None,"propositions":props,"complete":True,"proof_acceptance":False})
    from .campaign import run as run_discovery
    run_discovery(lanes,products,out/"no-historical-receipt.json","canary")
    plans=load(products/"CAMPAIGN_RESULTS.json")
    require(len(plans)==len(c["targets"]) and all(p["status"]=="DISCOVERY_RETRIEVAL_ONLY" and p["candidates"] for p in plans),"production retrieval canary failed")
    verify(products);reconstruct(products,out/"independent.sqlite")
    write(out/"JOIN_CANARY.json",{"status":"PASS_ACTUAL_COMPILER_LANE_AND_PROPOSITION_JOIN","lanes":sorted(x.name for x in lanes.iterdir()),"RH":"OPEN"})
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
    require(load(capsule/"CAMPAIGN_RESULTS.json")==[plans[0]],"capsule changed global plan")
    full_bytes=sum(x.stat().st_size for x in products.rglob("*") if x.is_file())
    capsule_bytes=sum(x.stat().st_size for x in capsule.rglob("*") if x.is_file())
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
    compared=compare_capsule_execution(a,b,plans[0])
    write(out/"CAPSULE_CANARY.json",{"status":"PASS_ACTUAL_COMPLETE_CANDIDATE_EQUIVALENCE","target":target,
        **compared,"full_bytes":full_bytes,"capsule_bytes":capsule_bytes,
        "projection":load(capsule/"CAPSULE.json"),"RH":"OPEN"})
    # A real alternate checker runs on the host selected by the existing workflow.
    from .alternate import qualify
    qualify(stage,products,executions,out/"alternate")
    from .harvest import harvest
    harvest(products,executions,out/"alternate",out/"morning",authority=authfile)
    from .journal_adapter import verify_execution
    for folder in executions.iterdir():
        row=verify_execution(folder,epoch)
        require(any(r["status"] in {"STOCK_REPLAY_COMPRESSED_CANDIDATE","STOCK_REPLAY_NEW_PROPOSITION"} for r in row["outcomes"]),"canary stock/consumer replay missing")
    q=load(out/"morning/QUALIFIED_COMPOSITIONS.json")["records"]
    require({r["target"] for r in q}=={p["id"] for p in plans} and all(r.get("fresh_stock_identity")=="PASS_EXACT" for r in q),"canary alternate qualification missing")
    gen=load(out/"alternate/generations/RECURSIVE_GENERATIONS.json")
    require(any(r.get("generation")==2 and r.get("status")=="PROVED_RECOMPOSED_COMPRESSED" and r.get("alternate_kernel")=="PASS"
                for r in gen["records"]),"canary two-generation provider reconstruction missing")
    verify(out/"morning")
    require(load(out/"morning/WORKFLOW_HARVEST.json")["recursive_research"]["qualified_recursive_compressions"]>=1,"recursive harvest failed to accept a valid parent chain")
    # Exercise the early/full qualification interface with actual bounded proofs.
    from .qualification_audit import reconcile,combine
    early_alt=out/"early-qualification"
    qualify(stage,products,executions,early_alt,0,len(plans),specialized=False,
            full_products=products,authority=authfile)
    primary=reconcile(products,executions,[out/"alternate"])
    early=reconcile(products,executions,[early_alt],products)
    require(early["records"] and not early["errors"],"actual early qualification fixture failed")
    united=combine(primary,early)
    from .qualification_audit import proof_key
    expected={proof_key(v["record"]) for a in (primary,early) for v in a["records"]}
    require({proof_key(v["record"]) for v in united}==expected
            and len(united)==len(expected) and any(len(v["origins"])>1 for v in united),
            "early proof deduplication differs")
    write(out/"EARLY_QUALIFICATION_CANARY.json",{"status":"PASS_ACTUAL_EARLY_INTERFACE_SAME_GRAPH_FIXTURE",
        "primary":len(primary["records"]),"early":len(early["records"]),"union":len(united),"RH":"OPEN"})
    # General provider generation is distinct from existing proof substitution.
    from .generation_controller import execute as generate
    generate(stage,products,executions,[out/"alternate"],out/"general-generations")
    general=load(out/"general-generations/PROVIDER_GENERATIONS.json")
    from .generation_assurance import verify_generations
    assurance=verify_generations(out/"general-generations",general,products,executions,out/"alternate")
    require(assurance["status"]=="PASS_EXACT_GENERATION_RECONCILIATION" and assurance["waves"],
            "general provider independent evidence reconciliation failed")
    write(out/"GENERATION_ASSURANCE_CANARY.json",assurance)
    require(any(r["origin_target"]=="canary-new-proposition" for r in general["registry"]),"fresh proposition provider not materialized")
    require(any(r["target"]=="canary-provider-consequence" and r.get("alternate_kernel")=="PASS"
             and r["closure"]["provider_nodes"] for wave in general["waves"] for r in wave["qualified_using_new_provider"]),
            "general provider was not used in an independently qualified distinct consequence")
    write(out/"PIPELINE_CANARY.json",{"schema":"OPICA_R7_PIPELINE_CANARY_V1",**identity(),"epoch":epoch,
          "status":"PASS_PRODUCTION_PIPELINE_CANARY_ONLY","targets":len(plans),"qualified":len(q),
          "two_generation_replay":True,"general_provider_consequence":True,"actual_compiler_join":True,"capsule_equivalence":True,
          "independent_discovery":load(authfile)["independent_discovery"]["status"]=="PASS_EXACT_RECONSTRUCTED_DISCOVERY",
          "independent_generation_assurance":True,"early_qualification_interface":True,"RH":"OPEN"})
    seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","receipt","out"):a.add_argument(n,type=Path)
    x=a.parse_args();execute(x.stage,x.receipt,x.out)
