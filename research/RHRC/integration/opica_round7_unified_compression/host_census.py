"""Independent historical host compiler population, never merged into 4.35 graphs."""
from __future__ import annotations
import argparse
import subprocess
import time
from pathlib import Path
from .common import REPO, HERE, git, identity, load, require, safe_output, sha, digest, write
from .compiler_export import source_inventory, batch, closure_partition, run
from .transport import seal

def pins(repo):
    require((repo/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.33.0-rc2",
            "historical host toolchain changed")
    lock=load(repo/"lake-manifest.json")["packages"]
    require([x["rev"] for x in lock if x["name"]=="mathlib"]==["51e6992efd06126df61a496bebf8f49482a4e129"],
            "historical host Mathlib changed")
    for entry in lock:
        dep=repo/".lake/packages"/entry["name"]
        require(git("rev-parse","HEAD",repo=dep).decode().strip()==entry["rev"],"host dependency drift")
        require(not git("status","--porcelain","--untracked-files=no",repo=dep).strip(),"dirty host dependency")
    version=subprocess.check_output(["lake","env","lean","--version"],cwd=repo,text=True).strip()
    require("version 4.33.0-rc2" in version,"actual host compiler changed")
    return {"compiler":version,"lock_sha256":sha(repo/"lake-manifest.json"),
            "toolchain_sha256":sha(repo/"lean-toolchain")}

def census(out,lane,groups,repo=REPO):
    out=safe_output(out)
    from .resource_guard import remaining
    deadline=time.monotonic()+remaining(15000)
    require(0<=lane<groups==2,"fixed host partition required")
    from .provenance import baseline
    policy,_=baseline()
    is_preimport=repo.resolve()!=REPO.resolve()
    source_id=identity(repo)
    if is_preimport:require(source_id=={"head":policy["head"],"tree":policy["tree"]},"wrong preimport checkout")
    initial=pins(repo)
    inv=source_inventory(repo,repo=repo)
    import re
    chosen={m for m in inv if m=="Zeta23" or m.startswith("Zeta23.")}
    excluded=set(inv)-chosen
    # Imports are source classification only. The compiler remains authoritative.
    imports={}
    for m in chosen:
        text=(repo/inv[m]["path"]).read_text(encoding="utf-8")
        imports[m]={x for line in text.splitlines() if re.match(r"^\s*(?:public |private )?import\s+",line)
                    for x in re.sub(r"^\s*(?:public |private )?import\s+","",line).split()
                    if x.startswith(("Zeta23Arithmetic","Zeta23WindowArithmetic","Zeta23."))}
    while True:
        bad={m for m in chosen if any(x in excluded or x not in inv for x in imports[m])}
        if not bad:break
        excluded|=bad;chosen-=bad
    chosen=sorted(chosen);excluded=sorted(excluded)
    selected=[m for i,m in enumerate(chosen) if i%groups==lane]
    ident={**identity(),**initial,"id":"preimport-host" if is_preimport else "historical-host","source_head":source_id["head"],"source_tree":source_id["tree"],"source_digest":digest(inv),"run":__import__("os").environ.get("GITHUB_RUN_ID"),"attempt":__import__("os").environ.get("GITHUB_RUN_ATTEMPT")}
    write(out/"EPOCH_MANIFEST.json",ident)
    write(out/"SOURCE_INVENTORY.json",{"selected":selected,"other_partitions":sorted(set(chosen)-set(selected)),
          "not_in_host_library":excluded,"local_source_files":len(inv)})
    rows=[];closure=None
    try:
        require(run(repo,["lake","build","Zeta23.RHRC.OpicaTypeExprExport"],out/"codec.log",1800)==0,
                "host codec failed")
        src=out/"audit-tool";src.mkdir();copy=src/"UnifiedExport.lean"
        copy.write_bytes((REPO/"verification/opica-round7/UnifiedExport.lean").read_bytes())
        obj=repo/".lake/build/lib/lean";obj.mkdir(parents=True,exist_ok=True)
        require(run(repo,["lake","env","lean","-R",str(src),"-o",str(obj/"UnifiedExport.olean"),str(copy)],
                    out/"exporter.log",600)==0,"host exporter failed")
        size=load(HERE/"SEARCH_BUDGETS.json")["type_batch_modules"]
        for i in range(0,len(selected),size):
            group=selected[i:i+size];label=f"batch-{i//size:04d}"
            if time.monotonic()+1800>=deadline:
                record={"status":"DEADLINE_NOT_RUN","modules":group}
            else:
                record=batch(repo,out/label,group,deadline=deadline-1200)
            rows.append({"batch":label,**record})
            write(out/f"receipt-{i//size:04d}.json",rows[-1])
        built=[m for b in rows if b["status"] in {"COMPLETE","PARTIAL_TYPE_FAILURES"} for m in b["modules"]]
        if built and time.monotonic()+120<deadline:
            closure=closure_partition(repo,out/"closure",built,max(1,int(deadline-time.monotonic()-60)))
        require(pins(repo)==initial,"historical host pins changed")
        require(source_inventory(repo,repo=repo)==inv,"historical host source changed")
    except (ValueError,OSError,KeyError,subprocess.SubprocessError) as exc:
        write(out/"BLOCKER.json",{"status":"BLOCKED_HOST_EXPORT","reason":str(exc)[:1800]})
    finally:
        done={m for b in rows for m in b["modules"]}
        remaining=sorted(set(selected)-done)
        complete=(not remaining and bool(rows) and all(b["status"]=="COMPLETE" for b in rows)
                  and closure is not None and closure["status"]=="COMPLETE" and not (out/"BLOCKER.json").exists())
        write(out/"HOST_COVERAGE.json",{"epoch":ident,"lane":lane,"groups":groups,"batches":rows,
              "closure":closure,"remaining":remaining,"complete_partition":complete,
              "cross_epoch_join":"FORBIDDEN_WITHOUT_INDEPENDENT_TYPE_AND_SOURCE_TRANSPORT"})
        seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("out",type=Path);a.add_argument("lane",type=int)
    a.add_argument("--repo",type=Path,default=REPO);x=a.parse_args();census(x.out,x.lane,2,x.repo)
