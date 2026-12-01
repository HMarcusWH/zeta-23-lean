"""Actual large arithmetic supplier closure using the same bounded worker."""
import argparse
import time
from pathlib import Path
from .common import identity,require,safe_output,write,digest
from .recursive_provider import stock
from .prepare_worker import prepare
from .transport import seal

def run(stage,out):
    out=safe_output(out)
    prepare(stage,out/"unused",out/"worker-build","calibration")
    body=("import Zeta23Arithmetic.NativePrincipal\nimport CandidateAudit\n"
          "run_cmd OPICAUnifiedR7.Candidate.runLargeCalibration\n")
    started=time.monotonic();deadline=started+1500
    a,mem=stock(stage,out/"first",body,deadline)
    b,mem2=stock(stage,out/"independent",body,deadline)
    require(a==b and mem==mem2,"large real compiler replay differs")
    require(len(mem)==a["count"] and len(mem)>=100000,"large compiler closure benchmark denominator too small")
    write(out/"LARGE_KERNEL_CANARY.json",{"schema":"OPICA_R7_LARGE_KERNEL_CANARY_V1",**identity(),
        "status":"PASS_ACTUAL_LARGE_STOCK_REPLAY_ONLY","declarations":len(mem),"receipt_sha256":digest(a),
        "elapsed_milliseconds":int((time.monotonic()-started)*1000),"proof_acceptance":False,"RH":"OPEN"})
    seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("stage",type=Path);a.add_argument("out",type=Path)
    x=a.parse_args();run(x.stage,x.out)
