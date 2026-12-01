"""Build only evaluator-selected imports and audit modules in the pinned stage."""
from __future__ import annotations
import argparse
from pathlib import Path
import subprocess
from .common import REPO,load,require,safe_output,sha,write,local
from .compiler_export import run,checked_modules
from ..opica_composition.executor import lean_name

TOOLS=("UnifiedExport","CandidateAudit","ComparatorTarget","Calibration")
CALIBRATION_IMPORTS=("Zeta23Arithmetic.Lib.General.LinearAlgebra.Base",
                    "Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel",
                    "Zeta23.RHRC.OpicaComposition.Elaborate",
                    "Zeta23.RHRC.OpicaComposition.Export",
                    "Zeta23.OPICANativeTerminal.AuditCore")

def prepare(stage,products,out,lane,*,import_timeout=10800,followup_reserve=0):
    out=safe_output(out)
    modules=set(CALIBRATION_IMPORTS)
    tools=list(TOOLS)
    from .provider_registry import proposition_modules
    props=proposition_modules()
    if lane!="calibration":
        if (products/"CAPSULE.json").is_file():
            from .graph_capsule import verify_capsule
            verify_capsule(products,products.parent/"r7-authority/GLOBAL_FREEZE.json",lane)
        data=load(products/"CAMPAIGN_RESULTS.json")
        found=[r for r in data if r["id"]==lane]
        require(len(found)==1,"unknown governed target lane")
        if "frozen" in found[0]:
            modules.update(found[0]["frozen"]["target"]["imports"])
            for name in sorted(modules & set(props)):
                modules.remove(name);modules.update(props[name]["imports"]);tools.append(name)
    modules.discard("Calibration")
    for m in modules:lean_name(m)
    from .resource_guard import remaining
    import_budget=min(import_timeout,remaining(21600)-followup_reserve)
    require(import_budget>0,"insufficient cold preparation budget with followup reserve")
    write(out/"PREPARATION_BUDGET.json",{"import_seconds":import_budget,"followup_reserve_seconds":followup_reserve})
    require(run(stage,["lake","build",*sorted(m for m in modules if local(m))],out/"import-build.log",import_budget)==0,
            "selected import build failed")
    src=out/"audit-source";src.mkdir()
    obj=stage/".lake/build/lib/lean";obj.mkdir(parents=True,exist_ok=True)
    for name in tools:
        path=REPO/"verification/opica-round7"/(name+".lean")
        copy=src/path.name;copy.write_bytes(path.read_bytes())
        log=out/(name+".log")
        code=run(stage,["lake","env","lean","-R",str(src),"-o",str(obj/(name+".olean")),str(copy)],log,600)
        if code:
            print(log.read_text(encoding="utf-8",errors="replace")[-12000:],flush=True)
        require(code==0,"R7 evaluator compile failed: "+name)
    write(out/"WORKER_BUILD.json",{"modules":sorted(modules),
          "audit_sources":{p.name:sha(p) for p in sorted(src.iterdir())},
          "compiler":subprocess.check_output(["lake","env","lean","--version"],cwd=stage,text=True).strip(),
          "scope":"SELECTED_IMPORTS_AND_AUDIT_TOOLS_NOT_CANDIDATE_PROOF"})
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for k in ("stage","products","out"):a.add_argument(k,type=Path)
    a.add_argument("lane");x=a.parse_args();prepare(x.stage,x.products,x.out,x.lane)
