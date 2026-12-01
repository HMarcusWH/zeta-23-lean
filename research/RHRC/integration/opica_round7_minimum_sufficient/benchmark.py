"""Frozen repeated measurements; non-comparable historical configurations remain open."""
from __future__ import annotations
import argparse, shutil, time, subprocess, sys
from pathlib import Path
from .policy import OPEN,read
from .dispositions_v2 import complete_search
from .compiler import check_graph,epoch as stage_epoch,overlay,source_files,run
from .orchestrator import execute_target
from ..opica_round7_unified_compression.common import HERE as BASE,load,require,write,safe_output,digest,sha
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.generation_controller import prepare_imports
from ..opica_round7_unified_compression.transport import seal,verify
from ..opica_round7_unified_compression.resource_guard import remaining

def trial_keys():
    p=read("BENCHMARK_POLICY.json")
    return [(tid,system,cache,rep) for tid in p["calibration"]+p["held_out"]
             for system in p["reference_systems"] for rep in range(1,p["repetitions"]+1) for cache in p["cache_modes"]]

def measurement(work,row):
    """Report observed measurements only; no inferred resource or reference numbers."""
    metrics={k:None for k in read("BENCHMARK_POLICY.json")["required_metrics"]}
    sources={};inapplicable={};resource=load(work/"TRIAL_RESOURCE.json")
    require(resource["schema"]=="OPICA_MSM_TRIAL_RESOURCE_V2"
            and resource["target"]==row["id"] and resource["result_sha256"]==sha(work/"trial/TARGET_RESULT.json")
            and type(resource["elapsed_ms"]) is int and resource["elapsed_ms"]>=0,
            "benchmark trial resource identity differs")
    require(resource["rss_scope"]=="LINUX_ISOLATED_TRIAL_MAX_INDIVIDUAL_PROCESS_RSS"
            and all(type(resource[k]) is int and resource[k]>0 for k in ("self_peak_rss_bytes","peak_rss_bytes"))
            and type(resource["waited_children_peak_rss_bytes"]) is int and resource["waited_children_peak_rss_bytes"]>=0
            and resource["peak_rss_bytes"]==max(resource["self_peak_rss_bytes"],resource["waited_children_peak_rss_bytes"]),
            "benchmark trial RSS observation differs")
    metrics["peak_rss_bytes"]=resource["peak_rss_bytes"]
    sources["trial_resource"]=sha(work/"TRIAL_RESOURCE.json")
    if row["status"]=="QUALIFIED_EXACT_PROPOSITION":
        q=work/"trial"/row["qualification_path"];r=load(q/"QUALIFICATION.json")
        require(r==row["qualified"],"benchmark qualification mismatch")
        closure=r["closure"]
        for k,field in {"raw_closure":"candidate_count","expanded_closure":"expanded_candidate_count",
                        "arithmetic_closure":"arithmetic_count","proof_dag_bytes":"proof_dag_bytes",
                        "proof_dag_nodes":"proof_dag_nodes","module_footprint":"modules"}.items():
            metrics[k]=closure[field]
        sources["qualification"]=sha(q/"QUALIFICATION.json")
        # These are observed end-to-end stock worker timings, not Lean-only CPU time.
        for phase,k in (("producer","compile_ms"),("fresh-stock","fresh_replay_ms")):
            p=q/phase/"STOCK_REPLAY.json";receipt=load(p)
            metrics[k]=receipt["worker"].get("elapsed_milliseconds")
            sources[phase]=sha(p)
        cp=q/"COMPARATOR_RESOURCE.json";cr=load(cp)
        require(cr["schema"]=="OPICA_MSM_COMPARATOR_RESOURCE_V1" and cr["exit_code"]==0
                and cr["log_sha256"]==sha(q/"comparator.log")
                and type(cr["elapsed_ms"]) is int and cr["elapsed_ms"]>=0
                and cr["scope"]=="OBSERVED_COMPARATOR_WALL_TIME","comparator metric differs")
        metrics["alternate_ms"]=cr["elapsed_ms"];sources["comparator_resource"]=sha(cp)
    elif complete_search(row):
        for k in ("raw_closure","expanded_closure","arithmetic_closure","proof_dag_bytes","proof_dag_nodes",
                  "module_footprint","compile_ms","fresh_replay_ms","alternate_ms"):
            inapplicable[k]="NO_SELECTED_QUALIFIED_PROOF"
    # This benchmark deliberately has no provider materialization phase.
    # Do not call a missing measurement a zero-cost provider construction.
    inapplicable["provider_construction_ms"]="NO_PROVIDER_CONSTRUCTION_IN_THIS_TRIAL"
    metrics["disk_bytes"]=sum(p.stat().st_size for p in work.rglob("*") if p.is_file() and not p.is_symlink())
    require(all(v is None or type(v) is int and v>=0 for v in metrics.values()),"invalid benchmark measurement")
    missing=sorted(k for k,v in metrics.items() if v is None and k not in inapplicable)
    return {"values":metrics,"sources":sources,"trial_elapsed_ms":resource["elapsed_ms"],
            "inapplicable":inapplicable,"missing":missing,
            "timing_scope":"OBSERVED_ISOLATED_STOCK_WORKER_ELAPSED",
            "disk_scope":"RETAINED_TRIAL_FILES_NOT_PEAK_DISK",
            "rss_scope":resource["rss_scope"],
            "complete":complete_search(row) and not missing,
            "comparison":"NO_DOMINANCE_UNTIL_COMPLETE_COMPARABLE_MEASUREMENTS"}

def target_for(tid):
    p=read("BENCHMARK_POLICY.json")
    require(tid in p["calibration"]+p["held_out"],"unreviewed benchmark target")
    t=next(t for t in load(BASE/"TARGETS.json")["targets"] if t["id"]==tid)
    t={**t,"id":"benchmark-"+tid,"kind":t.get("kind","type"),"prerequisites":[],
       "exclude_suppliers":sorted(set(t.get("exclude_suppliers",[]))|{t["exclude_supplier"]}),
       "required_denials":[],"calibration":tid in p["calibration"],"terminal_candidate":False}
    # Independent held-out authority: forbid all held-out roots and reverse dependencies.
    # No provider or gold recipe enters this benchmark.
    if tid in p["held_out"]:
        t["exclude_suppliers"]=sorted(set(t["exclude_suppliers"])|{x["root"] for x in load(BASE/"TARGETS.json")["targets"] if x["id"] in p["held_out"]})
    return t

def execute(stage,result,shared,out,index,system="MSM"):
    p=read("BENCHMARK_POLICY.json");ids=p["calibration"]+p["held_out"]
    require(type(index)is int and 0<=index<len(ids),"benchmark index outside manifest")
    tid=ids[index];e=check_graph(shared);actual=stage_epoch(stage,result,"research")
    for k in ("head","tree","compiler","effective_source_digest","package_lock_sha256","run","attempt","definition_sha256"):
        require(e[k]==actual[k],"benchmark epoch differs")
    require(system in p["reference_systems"],"unreviewed benchmark system")
    t=target_for(tid)
    from .historical_retrieval_v4 import SCOPE
    out=safe_output(out);deadline=time.monotonic()+remaining(17400)
    working=out/"benchmark.sqlite";shutil.copyfile(shared/"graph.sqlite",working)
    graph=Graph(working,existing=True);records=[];errors=[]
    try:
        with overlay(stage,"research",result) as ov:
            for rep in range(1,p["repetitions"]+1):
                for cache in p["cache_modes"]:
                    key={"target":tid,"system":system,"cache":cache,"rep":rep}
                    if time.monotonic()>=deadline-300:
                        records.append({**key,"status":"DEFERRED_CONFIGURED_BUDGET"});continue
                    start=time.monotonic()
                    if cache=="COLD":
                        build=stage/".lake/build"
                        if build.exists():shutil.rmtree(build)
                    work=out/(str(rep)+"-"+cache);work.mkdir()
                    root=graph.target_statement(t["root"],t["kind"])
                    try:
                        require(root,"benchmark target not exported")
                        # Each trial has a fresh interpreter, so prior repetitions do not contaminate RSS high-water marks.
                        write(work/"TRIAL_REQUEST.json",{"epoch":e,"target":t,"system":system})
                        budget=int(deadline-time.monotonic())
                        require(budget>300,"benchmark trial deadline exhausted")
                        require(run(stage,[sys.executable,"-B","-c",
                            "import sys,runpy;sys.path.insert(0,sys.argv.pop(1));runpy.run_module('research.RHRC.integration.opica_round7_minimum_sufficient.benchmark_trial_v5',run_name='__main__')",str(BASE.parents[3]),
                            str(stage),str(ov),str(working),str(work),str(budget)],work/"trial-worker.log",budget)==0,
                            "isolated benchmark trial blocked")
                        row=load(work/"trial/TARGET_RESULT.json")
                        elapsed=load(work/"TRIAL_RESOURCE.json")["elapsed_ms"]
                        records.append({**key,"status":row["status"],"result":row,
                            "elapsed_ms":elapsed,
                            "cache_scope":"PROJECT_BUILD_RESET" if cache=="COLD" else "IMMEDIATELY_FOLLOWING_REPETITION",
                            "metrics_scope":"ACTUAL_AVAILABLE_METRICS_ONLY","comparison_scope":"CURRENT_MSM" if system=="MSM" else SCOPE,
                            "measurements":measurement(work,row)})
                    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:
                        records.append({**key,"status":"BLOCKED_MEASUREMENT","reason":str(exc)[:1000]})
    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:errors.append(str(exc)[:1500])
    finally:graph.db.close();working.unlink(missing_ok=True)
    observed={(r["target"],r["system"],r["cache"],r["rep"]) for r in records}
    for target,system_name,cache,rep in trial_keys():
        if target!=tid or (target,system_name,cache,rep) in observed or system_name!=system:continue
        records.append({"target":target,"system":system_name,"cache":cache,"rep":rep,
            "status":"BLOCKED_MEASUREMENT",
            "comparison":"NO_CROSS_EPOCH_OR_UNMEASURED_COMPARISON"})
    write(out/"MSM_BENCHMARK_PARTITION.json",{"schema":"OPICA_MSM_BENCHMARK_PARTITION_V1","epoch":e,
          "index":index,"system":system,"records":records,"errors":errors,"claims":OPEN})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","result","shared","out"):a.add_argument(n,type=Path)
    a.add_argument("index",type=int);a.add_argument("--system",default="MSM");x=a.parse_args();execute(x.stage,x.result,x.shared,x.out,x.index,x.system)
