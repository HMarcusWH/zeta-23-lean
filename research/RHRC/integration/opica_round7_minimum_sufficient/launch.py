"""Require independent MSM preflight evidence on the same V10 authorized commit."""
from __future__ import annotations
import argparse,os
from pathlib import Path
from .policy import OPEN,policy_digest,check_contract
from .compiler import verify_export
from ..opica_round7_unified_compression.common import identity,load,loads,require,write,digest,sha
from ..opica_round7_unified_compression.launch_guard import run_identity,api,artifact
from ..opica_round7_unified_compression.transport import verify
from ..opica_round7_unified_compression.qualification_audit import stock_receipt
from ..opica_round7_unified_compression.alternate import check_log

JOBS={"msm-contracts","msm-intake","msm-target-preflight","msm-canary"}

def summary(root,out):
    r=run_identity();jobs=loads(os.environ["UPSTREAM"])
    require(set(jobs)==JOBS and all(x["result"]=="success" for x in jobs.values()),"MSM preflight job incomplete")
    c=load(root/"contracts"/"MSM_CONTRACT.json")
    require(c=={**check_contract(),"run":r["run"],"attempt":r["attempt"]},"MSM contract receipt differs")
    from .falsification_v5 import report
    finite=load(root/"contracts"/"MSM_FALSIFICATION_PREFLIGHT.json")
    require(finite==report(),"independent finite falsification preflight differs")
    from .historical_end_to_end_v8 import capability,PINS
    from .policy import read
    policy=read("BENCHMARK_POLICY.json")
    catalog={"records":[capability(s,t) for s in sorted(PINS) for t in policy["calibration"]+policy["held_out"]],"claims":OPEN}
    require(load(root/"contracts"/"MSM_HISTORICAL_CAPABILITIES.json")==catalog,"historical capability registry differs")
    folders=[root/"target-0",root/"target-1"];defs=[]
    for f in folders:
        verify(f);q=verify_export(f/"definitions");wrapper=load(f/"MSM_TARGET_PREFLIGHT.json")
        require(wrapper["definition_export"]==q and all(q["epoch"][k]==v for k,v in r.items()),"MSM export epoch differs")
        defs.append(q)
    require(defs[0]["types"]==defs[1]["types"] and defs[0]["graph_sha256"]==defs[1]["graph_sha256"],"independent target exports differ")
    corpus=root/"intake";verify(corpus);i=load(corpus/"MSM_CORPUS.json")
    require(i["schema"]=="OPICA_MSM_CORPUS_V2" and i["status"]=="PASS_INVENTORY_ONLY"
            and all(i[k]==v for k,v in r.items()) and i["policy_sha256"]==policy_digest()
            and i["source_mapping_sha256"]==sha(corpus/"MSM_HISTORICAL_MAPPING.json"),"MSM corpus mismatch")
    can=root/"canary";verify(can);v=load(can/"MSM_CANARY.json")
    require(v["status"]=="PASS_REAL_MSM_CANARY_ONLY" and v["capsule_equal"] is True and v["actual_forbidden_rejection"] is True and v["same_attempt_candidate_resume"] is True
            and all(v["epoch"][k]==x for k,x in r.items()) and v["epoch"]["msm_scope"]=="canary","MSM real canary absent")
    from .policy import targets
    require({x["id"] for x in v["records"]}=={x["id"] for x in targets("canary")},"canary denominator differs")
    from .execution_context_v4 import admit_wave,provider_context
    prior=[]
    require([x["id"] for x in v["records"]]==[t["id"] for t in targets("canary")],"canary target order differs")
    for x in v["records"]:
        require(x["provider_context"]==provider_context(prior),"canary wave context differs")
        folder=can/"targets"/x["id"];verify(folder)
        q=folder/x["qualification_path"];verify(q)
        require(load(folder/"TARGET_RESULT.json")==x and load(q/"QUALIFICATION.json")==x["qualified"],"canary qualification wrapper mismatch")
        rec=x["qualified"];require(rec["status"]=="QUALIFIED_EXACT_PROPOSITION" and rec["alternate_kernel"]=="PASS","canary proof not qualified")
        body=(q/"producer/REQUEST.lean").read_text(encoding="utf-8")
        a,m=stock_receipt(q/"producer",body)
        for f in ("independent","fresh-stock"):
            b,n=stock_receipt(q/f,body);require(a==b and m==n,"canary proof replay mismatch")
        require(digest(a)==rec["compiler_result_sha256"] and sha(q/"comparator.log")==rec["alternate_log_sha256"],"canary proof evidence differs")
        check_log(q/"comparator.log")
        if x.get("provider"):
            from ..opica_round7_unified_compression.named_replay import check_named_replay
            p=x["provider"];w=folder/"provider";verify(w)
            require(load(w/"PROVIDER.json")==p,"canary named provider wrapper differs")
            body=(w/"producer/REQUEST.lean").read_text(encoding="utf-8")
            a,m=stock_receipt(w/"producer",body,p["module"])
            b,n=stock_receipt(w/"independent",body,p["module"])
            require(a==b and m==n and digest(sorted(m-{p["declaration"]}))==rec["membership_sha256"],"canary provider membership differs")
            t=check_named_replay(a,p["declaration"],rec["compiler_result_sha256"],rec["proof_sha256"],rec["type_sha256"])
            require(t==p["named_replay_transport"]==load(w/"NAMED_REPLAY_TRANSPORT.json"),"canary named transport differs")
            admit_wave(prior,[p]);prior.append(p)
    require(len(prior)==v["provider_count"],"canary provider count differs")
    write(out,{"schema":"OPICA_MSM_PREFLIGHT_V1",**r,"policy_sha256":policy_digest(),"jobs":jobs,
       "types":defs[0]["types"],"definition_graph_sha256":defs[0]["graph_sha256"],"canary_sha256":digest(v),
       "corpus_complete":i["complete"],"corpus_manifest_sha256":i["manifest_sha256"],
       "corpus_input_transport":i["input_transport"],"finite_falsification_sha256":digest(finite),
       "historical_capabilities_sha256":digest(catalog),"implementation_blockers":implementation_blockers(),
       "status":"PASS_PREFLIGHT_ONLY","claims":OPEN})

def implementation_blockers():
    """Fail closed before long work, not only after expensive harvest."""
    from .policy import read,targets,historical_leads
    from ..opica_round7_unified_compression.common import HERE as BASE
    ids={t["id"] for t in targets()}|{t["id"] for t in load(BASE/"TARGETS.json")["targets"]}
    missing=[r["id"] for r in historical_leads() if r["mandatory"] and r["target"] not in ids]
    blockers=[{"kind":"MISSING_HISTORICAL_TARGET","id":name} for name in sorted(missing)]
    # The V4 adapters replay pinned historical retrieval code against a common
    # current compiler input. That is not a full historical environment replay.
    blockers.extend({"kind":"MISSING_BENCHMARK_EXECUTION_ADAPTER","id":name,
                     "reason":"NATIVE_REPLAY_ADAPTER_REQUIRES_PINNED_ENVIRONMENT_AND_INDEPENDENT_QUALIFICATION"}
                    for name in read("BENCHMARK_POLICY.json")["reference_systems"] if name!="MSM")
    reasons={"MSM_PROVIDER_GENERATIONS":"INDEPENDENT_WAVE_AUDIT_AUTHORED_NOT_PRODUCTION_QUALIFIED",
             "MSM_FALSIFICATION":"FINITE_CONTROLS_IMPLEMENTED_FULL_SOURCE_MATCHED_REPLAY_OPEN",
             "MSM_CHECKPOINT_RESUME":"CROSS_ATTEMPT_PROVIDER_FREE_REVALIDATION_AUTHORED_FULL_LANE_AND_ALL_CONTEXTS_QUALIFICATION_OPEN"}
    blockers.extend({"kind":"UNIMPLEMENTED_PRODUCTION_ACCEPTANCE","id":name,"reason":reason}
                    for name,reason in reasons.items())
    return blockers

def authorize(base_launch,out,corpus_path):
    blockers=implementation_blockers()
    require(not blockers,"mandatory implementation incomplete: "+repr(blockers))
    r=run_identity();base=load(base_launch)
    require(base["status"]=="PASS" and all(base[k]==v for k,v in r.items()),"base launch differs")
    run=base["canary_run"];attempt=base["canary_attempt"]
    row=artifact(run,f"round7-msm-preflight-{run}-{attempt}")
    require(row["schema"]=="OPICA_MSM_PREFLIGHT_V1" and row["status"]=="PASS_PREFLIGHT_ONLY"
       and all(row[k]==v for k,v in identity().items()) and row["run"]==str(run) and row["attempt"]==str(attempt)
       and row["policy_sha256"]==policy_digest() and row["claims"]==OPEN,"MSM exact-head preflight differs")
    require(row["corpus_complete"] is True and row["corpus_manifest_sha256"],"mandatory historical corpus not available in preflight")
    verify(corpus_path);current=load(corpus_path/"MSM_CORPUS.json")
    require(current["complete"] is True and all(current[k]==v for k,v in r.items())
            and current["policy_sha256"]==policy_digest() and current["manifest_sha256"]==row["corpus_manifest_sha256"]
            and current["input_transport"]==row["corpus_input_transport"]
            and current["source_mapping_sha256"]==sha(corpus_path/"MSM_HISTORICAL_MAPPING.json"),
            "campaign historical corpus differs from exact preflight")
    jobs=api(f"actions/runs/{run}/attempts/{attempt}/jobs?per_page=100")["jobs"]
    wanted={"msm-contracts","msm-intake","msm-canary","msm-canary-summary","msm-target-preflight (0)","msm-target-preflight (1)"}
    for name in wanted:require(sum(j["name"]==name and j["conclusion"]=="success" for j in jobs)==1,"MSM preflight job missing: "+name)
    write(out,{"schema":"OPICA_MSM_LAUNCH_V1",**r,"base_launch_sha256":sha(base_launch),"preflight_sha256":digest(row),
       "policy_sha256":policy_digest(),"corpus_manifest_sha256":current["manifest_sha256"],
       "corpus_receipt_sha256":sha(corpus_path/"MSM_CORPUS.json"),
       "status":"PASS_AUTHORIZED_RESEARCH_ONLY","claims":OPEN})

if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("mode",choices=["contracts","summary","authorize"]);a.add_argument("out",type=Path);a.add_argument("--inputs",type=Path);a.add_argument("--corpus",type=Path);x=a.parse_args()
    if x.mode=="contracts":write(x.out,{**check_contract(),"run":run_identity()["run"],"attempt":run_identity()["attempt"]})
    elif x.mode=="summary":summary(x.inputs,x.out)
    else:authorize(x.inputs,x.out,x.corpus)
