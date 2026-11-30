"""Frozen repeated measurements; non-comparable historical configurations remain open."""
from __future__ import annotations
import argparse, shutil, time, subprocess
from pathlib import Path
from .policy import OPEN,read
from .compiler import check_graph,epoch as stage_epoch,overlay,source_files,run
from .orchestrator import execute_target
from ..opica_round7_unified_compression.common import HERE as BASE,load,require,write,safe_output,digest,sha
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.generation_controller import prepare_imports
from ..opica_round7_unified_compression.transport import seal
from ..opica_round7_unified_compression.resource_guard import remaining

def trial_keys():
    p=read("BENCHMARK_POLICY.json")
    return [(tid,system,cache,rep) for tid in p["calibration"]+p["held_out"]
             for system in p["reference_systems"] for rep in range(1,p["repetitions"]+1) for cache in p["cache_modes"]]

def measurement(work,row):
    """Report observed measurements only; no inferred resource or reference numbers."""
    metrics={k:None for k in read("BENCHMARK_POLICY.json")["required_metrics"]}
    sources={}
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
        metrics["disk_bytes"]=sum(p.stat().st_size for p in work.rglob("*") if p.is_file() and not p.is_symlink())
    return {"values":metrics,"sources":sources,
            "missing":sorted(k for k,v in metrics.items() if v is None),
            "timing_scope":"OBSERVED_ISOLATED_STOCK_WORKER_ELAPSED",
            "disk_scope":"RETAINED_TRIAL_FILES_NOT_PEAK_DISK",
            "complete":all(v is not None for v in metrics.values()),
            "comparison":"NO_DOMINANCE_UNTIL_COMPLETE_COMPARABLE_MEASUREMENTS"}

def execute(stage,result,shared,out,index):
    p=read("BENCHMARK_POLICY.json");ids=p["calibration"]+p["held_out"]
    require(type(index)is int and 0<=index<len(ids),"benchmark index outside manifest")
    tid=ids[index];e=check_graph(shared);actual=stage_epoch(stage,result,"research")
    for k in ("head","tree","compiler","effective_source_digest","package_lock_sha256","run","attempt","definition_sha256"):
        require(e[k]==actual[k],"benchmark epoch differs")
    t=next(t for t in load(BASE/"TARGETS.json")["targets"] if t["id"]==tid)
    t={**t,"id":"benchmark-"+tid,"kind":t.get("kind","type"),"prerequisites":[],
       "exclude_suppliers":sorted(set(t.get("exclude_suppliers",[]))|{t["exclude_supplier"]}),
       "required_denials":[],"calibration":tid in p["calibration"],"terminal_candidate":False}
    # Independent held-out authority: forbid all held-out roots and reverse dependencies.
    # No provider or gold recipe enters this benchmark.
    if tid in p["held_out"]:
        t["exclude_suppliers"]=sorted(set(t["exclude_suppliers"])|{x["root"] for x in load(BASE/"TARGETS.json")["targets"] if x["id"] in p["held_out"]})
    out=safe_output(out);deadline=time.monotonic()+remaining(17400)
    working=out/"benchmark.sqlite";shutil.copyfile(shared/"graph.sqlite",working)
    graph=Graph(working,existing=True);records=[];errors=[]
    try:
        with overlay(stage,"research",result) as ov:
            for rep in range(1,p["repetitions"]+1):
                for cache in p["cache_modes"]:
                    key={"target":tid,"system":"MSM","cache":cache,"rep":rep}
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
                        prepare_imports(stage,ov,[root["module"]],work/"imports.log",deadline)
                        row=execute_target(stage,graph,e,t,[],work/"trial",deadline)
                        records.append({**key,"status":row["status"],"result":row,
                            "elapsed_ms":int((time.monotonic()-start)*1000),
                            "cache_scope":"PROJECT_BUILD_RESET" if cache=="COLD" else "IMMEDIATELY_FOLLOWING_REPETITION",
                            "metrics_scope":"ACTUAL_AVAILABLE_METRICS_ONLY","measurements":measurement(work,row)})
                    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:
                        records.append({**key,"status":"BLOCKED_MEASUREMENT","reason":str(exc)[:1000]})
    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:errors.append(str(exc)[:1500])
    finally:graph.db.close();working.unlink(missing_ok=True)
    observed={(r["target"],r["system"],r["cache"],r["rep"]) for r in records}
    for target,system,cache,rep in trial_keys():
        if target!=tid or (target,system,cache,rep) in observed:continue
        records.append({"target":target,"system":system,"cache":cache,"rep":rep,
            "status":"BLOCKED_HISTORICAL_OR_BASELINE_REPLAY_NOT_AVAILABLE" if system!="MSM" else "BLOCKED_MEASUREMENT",
            "comparison":"NO_CROSS_EPOCH_OR_UNMEASURED_COMPARISON"})
    write(out/"MSM_BENCHMARK_PARTITION.json",{"schema":"OPICA_MSM_BENCHMARK_PARTITION_V1","epoch":e,
          "index":index,"records":records,"errors":errors,"claims":OPEN})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","result","shared","out"):a.add_argument(n,type=Path)
    a.add_argument("index",type=int);x=a.parse_args();execute(x.stage,x.result,x.shared,x.out,x.index)
