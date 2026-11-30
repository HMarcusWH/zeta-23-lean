"""Real compiler/isolated worker calibration; no RH or research claim."""
from __future__ import annotations
import argparse
from pathlib import Path
import shutil
from .common import AXIOMS,digest,require,safe_output,write
from .research_controller import checked_run,worker_config,read_members,lean_json
from ..opica_composition.contracts import SearchBudget
from ..opica_composition.executor import worker_environment
from ..opica_composition.inventory import expression_hash

def run(stage,out,tmpfs):
    out=safe_output(out);work=tmpfs/"r7-calibration";work.mkdir()
    budget=SearchBudget(wall_seconds=180)
    worker=worker_config(stage,budget);before=worker_environment(worker)
    table=[]
    for n,m in (("And.intro","Init.Prelude"),
          ("isEmpty_iff_isVoid","Zeta23Arithmetic.Lib.General.LinearAlgebra.Base"),
          ("Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel.geometric_remainder",
           "Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel")):
        table.append({"id":digest({"declaration":n,"module":m}),"declaration":n,"module":m,"role":"constant"})
    c=lambda i:{"tag":"const","constant_id":table[i]["id"]}
    local=lambda i:{"tag":"local","binder_slot":i}
    app=lambda fn,*xs:{"tag":"app","function":fn,"arguments":list(xs)}
    plan=app(c(0),app(c(1),local(0)),app(c(2),local(1),local(2),local(3)))
    imports="import Calibration\nimport CandidateAudit\n"
    target="`OPICAUnifiedR7.Calibration.crossLibraryTarget \"value\""
    freeze=work/"freeze";freeze.mkdir()
    expected=checked_run(worker,freeze,"TargetFreeze.lean",imports+
             "run_cmd OPICAUnifiedR7.Candidate.exportFrozenTarget "+target+"\n",budget,b"OPICA_TARGET")
    require(expected["status"]=="STOCK_KERNEL_PASS","calibration type export failed")
    result=[]
    for lane,denied in (("producer",[]),("independent",[]),("forbidden-donor",["isEmpty_iff_isVoid"])):
        dest=work/lane;dest.mkdir()
        body=imports+"run_cmd OPICAUnifiedR7.Candidate.runAttempt "+target+" "+lean_json(plan)+" "+lean_json(table)+" "+lean_json(denied)+" \"[]\" true\n"
        row=checked_run(worker,dest,"OpicaAttempt.lean",body,budget,b"R7_CANDIDATE")
        if denied:
            require(row["status"]!="STOCK_KERNEL_PASS" and
                    "R7 forbidden transitive dependency" in (dest/"OpicaAttempt.lean.log").read_text(errors="replace"),
                    "forbidden donor negative control did not reject for the intended reason")
        else:
            require(row["status"]=="STOCK_KERNEL_PASS" and
                    expression_hash(row["result"]["type_expression"])==expression_hash(expected["result"]),
                    "actual calibration proof/type failed")
            members=read_members(dest)
            require({"isEmpty_iff_isVoid",table[2]["declaration"]}<=members,"calibration did not use both libraries")
            result.append({"record":row["result"],"members":sorted(members)})
    require(result[0]==result[1],"independent calibration replay differs")
    require(worker_environment(worker)==before,"calibration import objects changed")
    shutil.copytree(work,out/"native-evidence");shutil.rmtree(work)
    write(out/"PREFLIGHT.json",{"schema":"OPICA_R7_NATIVE_PREFLIGHT_V1","status":"PASS",
          "compiler_type_sha256":expression_hash(expected["result"]),"closure_count":len(result[0]["members"]),
          "cross_library":True,"independent_replay":True,"forbidden_donor_refused":True,
          "authority":"CALIBRATION_ONLY","RH":"OPEN"})
    from .transport import seal
    seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for k in ("stage","out","tmpfs"):a.add_argument(k,type=Path)
    x=a.parse_args();run(x.stage,x.out,x.tmpfs)
