"""Fresh stock provider replay inside the same cgroup/tmpfs/bwrap worker contract."""
from __future__ import annotations
import argparse
from pathlib import Path
import shutil
from .common import require,sha,write
from .research_controller import checked_run,worker_config,read_members
from ..opica_composition.contracts import SearchBudget
from ..opica_composition.executor import worker_environment
from .resource_guard import remaining

def execute(stage,work,tmpfs,wall,module="OpicaAttempt"):
    import re
    require(module=="OpicaAttempt" or re.fullmatch(r"R8Provider_[0-9a-f]{32}",module),"unreviewed worker result module")
    stage=stage.resolve();work=work.resolve()
    src=work/"REQUEST.lean"
    require(src.is_file() and not src.is_symlink(),"missing trusted provider request")
    body=src.read_text(encoding="utf-8")
    wall=remaining(wall)
    require(0<wall<=240,"provider stock worker deadline")
    budget=SearchBudget(wall_seconds=wall,heartbeats=2000000)
    dest=tmpfs/"stock";dest.mkdir(exist_ok=False)
    result={"status":"BLOCKED_RECOMPOSITION","request_sha256":sha(src)}
    try:
        worker=worker_config(stage,budget)
        before=worker_environment(worker)
        actual=checked_run(worker,dest,module+".lean",body,budget,b"R7_CANDIDATE")
        result["worker"]=actual["native"]
        require(actual["status"]=="STOCK_KERNEL_PASS","provider stock compilation failed")
        read_members(dest)
        require(worker_environment(worker)==before,"recursive worker import objects changed")
        result.update({"status":"STOCK_KERNEL_PASS","compiler_result":actual["result"],"environment":before})
    finally:
        shutil.copytree(dest,work/"native")
        write(work/"STOCK_REPLAY.json",result)
        shutil.rmtree(dest)
    require(result["status"]=="STOCK_KERNEL_PASS","recursive stock replay blocked")

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("stage","work","tmpfs"):a.add_argument(n,type=Path)
    a.add_argument("wall",type=int);a.add_argument("module",nargs="?",default="OpicaAttempt")
    x=a.parse_args();execute(x.stage,x.work,x.tmpfs,x.wall,x.module)
