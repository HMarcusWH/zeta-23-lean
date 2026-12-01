"""Compile the actual target inventory in the exact 4.35 stage before launch.

No graph search, no RH claim, and no use of historical compiler identities.
The proposition partition compiles and exports every independent goal body.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
from .common import HERE,REPO,identity,load,loads,require,safe_output,sha,write
from .compiler_export import run,proposition_export,print_compiler_diagnostic
from .transport import seal

def selected_roots(partition):
    roots=load(HERE/"ROOTS.json")["roots"]
    if partition=="arithmetic":
        return [r for r in roots if r["module"].startswith("Zeta23Arithmetic.")]
    native=[r for r in roots if not r["module"].startswith("Zeta23Arithmetic.")]
    require(partition in {"native-0","native-1","native-2"},"unknown target preflight partition")
    return [r for i,r in enumerate(native) if i%3==int(partition[-1])]

def check(stage,receipt,out,partition):
    out=safe_output(out);stage=stage.resolve();source=load(receipt);ident=identity()
    require({k:source[k] for k in ident}==ident and source["schema"]=="NATIVE_RATE_TRANSFER_FRONTIER_V1","target preflight source differs")
    src=out/"audit-tool";src.mkdir()
    obj=stage/".lake/build/lib/lean";obj.mkdir(parents=True,exist_ok=True)
    result={"schema":"OPICA_R7_TARGET_PREFLIGHT_V1",**ident,"partition":partition,"status":"BLOCKED","RH":"OPEN"}
    try:
        # Fail cheaply on the three known V6 incompatibilities in their affected
        # partitions. Other independent partitions retain their full coverage.
        if partition in {"native-2","propositions-1"}:
            from .stage_overlay import V3_PATHS,POLICY
            smoke=out/"compatibility-smoke";smoke.mkdir()
            rows=[];result["compatibility_smoke"]=rows
            result["compatibility_policy_sha256"]=sha(POLICY)
            for path in sorted(V3_PATHS):
                module=path.removesuffix(".lean").replace("/",".")
                log=smoke/(module+".log")
                rc=run(stage,["lake","build",module],log,15000)
                rows.append({"module":module,"returncode":rc,"log_sha256":sha(log)})
                if rc!=0:
                    print_compiler_diagnostic(log)
                    result["status"]="BLOCKED_COMPATIBILITY_SMOKE"
                    raise ValueError("compatibility smoke failed: "+module)
        require(run(stage,["lake","build","Zeta23.RHRC.OpicaTypeExprExport"],out/"codec.log",1800)==0,"target codec build failed")
        exporter=src/"UnifiedExport.lean"
        exporter.write_bytes((REPO/"verification/opica-round7/UnifiedExport.lean").read_bytes())
        require(run(stage,["lake","env","lean","-R",str(src),"-o",str(obj/"UnifiedExport.olean"),str(exporter)],
                    out/"exporter.log",600)==0,"target exporter compilation failed")
        if partition.startswith("propositions-"):
            modules=sorted(load(HERE/"TARGETS.json")["proposition_modules"])
            chosen={m for i,m in enumerate(modules) if i%3==int(partition[-1])}
            prop=proposition_export(stage,out/"propositions",src,obj,chosen)
            result["propositions"]=prop
            require(prop["status"]=="COMPLETE","independent proposition compilation/export failed")
        else:
            roots=selected_roots(partition)
            requested=[(r["declaration"],r["module"]) for r in roots]
            require(bool(requested) and len(set(requested))==len(requested),"invalid preflight root list")
            modules=sorted({m for _,m in requested});checked=[];records=[]
            for i in range(0,len(modules),4):
                group=modules[i:i+4];wanted=[r for r in requested if r[1] in group]
                folder=out/f"roots-{i//4:03d}";folder.mkdir()
                rec={"modules":group,"requested":[list(r) for r in wanted],"status":"BLOCKED"}
                try:
                    require(run(stage,["lake","build",*group],folder/"imports.log",15000)==0,"target module build failed")
                    driver=src/f"TargetRootCheck{i}.lean"
                    driver.write_text("import UnifiedExport\n"+"".join("import "+m+"\n" for m in group)+
                        "run_cmd OPICAUnifiedR7.checkRootIdentities #["+
                        ", ".join("("+json.dumps(n)+", "+json.dumps(m)+")" for n,m in wanted)+"]\n",encoding="utf-8")
                    require(run(stage,["lake","env","lean","-R",str(src),str(driver)],folder/"identities.log",900)==0,"actual root identity check failed")
                    rows=[loads(line.split(b"\t",1)[1]) for line in (folder/"identities.log").read_bytes().splitlines() if line.startswith(b"R7_TARGET_ROOTS\t")]
                    require(rows==[[list(r) for r in wanted]],"target root receipt differs")
                    checked.extend(rows[0]);rec["status"]="COMPLETE"
                except (ValueError,OSError,KeyError,TypeError) as exc:
                    rec["reason"]=str(exc)[:1200]
                    for log in (folder/"imports.log",folder/"identities.log"):
                        print_compiler_diagnostic(log)
                records.append(rec);write(folder/"receipt.json",rec)
            result["roots"]=checked;result["root_batches"]=records
            require({tuple(r) for r in checked}==set(requested),"target root population incomplete")
        result["status"]="PASS_TARGET_SOURCE_ONLY"
    finally:
        write(out/"TARGET_PREFLIGHT.json",result);seal(out)
    require(result["status"]=="PASS_TARGET_SOURCE_ONLY","target preflight incomplete")

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for name in ("stage","receipt","out"):a.add_argument(name,type=Path)
    a.add_argument("partition",choices=["arithmetic","native-0","native-1","native-2","propositions-0","propositions-1","propositions-2"])
    x=a.parse_args();check(x.stage,x.receipt,x.out,x.partition)
