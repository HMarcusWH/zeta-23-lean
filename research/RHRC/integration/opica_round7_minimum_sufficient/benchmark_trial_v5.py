"""One fresh Linux process per benchmark trial; no cumulative repetition RSS."""
from __future__ import annotations
import argparse,resource,sys,time
from pathlib import Path
from .orchestrator import execute_target
from .benchmark import trial_request,trial_binding
from .historical_retrieval_v4 import Adapter
from ..opica_round7_unified_compression.common import load,require,sha,write
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.generation_controller import prepare_imports
from ..opica_round7_unified_compression.resource_guard import remaining

def run_trial(stage,overlay,db,work,budget):
    require(sys.platform.startswith("linux"),"Linux RSS semantics required")
    request=load(work/"TRIAL_REQUEST.json")
    e,t,system=(request[k] for k in ("epoch","target","system"))
    key=request["key"];require(request==trial_request(e,key),"benchmark worker request differs")
    build=stage/".lake/build";before=build.is_dir();predecessor=None
    require(before==(key["cache"]=="WARM"),"benchmark project cache state differs")
    if key["cache"]=="WARM":
        cold=work.parent/(str(key["rep"])+"-COLD")
        prior=trial_binding(cold,load(cold/"trial/TARGET_RESULT.json"),e,{**key,"cache":"COLD"})
        require(prior["build_present_after"],"warm trial has no observed cold build")
        predecessor=sha(cold/"TRIAL_RESOURCE.json")
    start=time.monotonic();deadline=start+remaining(budget)
    adapter=None if system=="MSM" else Adapter(system)
    graph=Graph(db,existing=True)
    try:
        root=graph.target_statement(t["root"],t["kind"])
        require(root,"benchmark target not exported")
        prepare_imports(stage,overlay,[root["module"]],work/"imports.log",deadline)
        row=execute_target(stage,graph,e,t,[],work/"trial",deadline,retrieval_adapter=adapter)
    finally:graph.db.close()
    # Linux ru_maxrss is KiB: self and waited descendants' largest individual
    # process, not aggregate concurrent RSS or a cgroup memory peak.
    own=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024
    child=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024
    write(work/"TRIAL_RESOURCE.json",{"schema":"OPICA_MSM_TRIAL_RESOURCE_V3",
          "trial_key":key,"request_sha256":sha(work/"TRIAL_REQUEST.json"),
          "build_present_before":before,"build_present_after":build.is_dir(),"cold_predecessor_sha256":predecessor,
          "target":row["id"],"elapsed_ms":int((time.monotonic()-start)*1000),
          "result_sha256":sha(work/"trial/TARGET_RESULT.json"),
          "rss_scope":"LINUX_ISOLATED_TRIAL_MAX_INDIVIDUAL_PROCESS_RSS",
          "self_peak_rss_bytes":own,"waited_children_peak_rss_bytes":child,"peak_rss_bytes":max(own,child)})

if __name__=="__main__":
    p=argparse.ArgumentParser()
    for n in ("stage","overlay","db","work"):p.add_argument(n,type=Path)
    p.add_argument("budget",type=int)
    a=p.parse_args();run_trial(a.stage,a.overlay,a.db,a.work,a.budget)
