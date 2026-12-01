"""Execute deterministic module batches and a complete root-closure lane.

All compiler inputs are reconstructed by the existing pinned native stage.
A failed build or incomplete row export is preserved, never silently skipped.
"""
from __future__ import annotations
import argparse
from collections import Counter
import json
import os
import signal
import time
from pathlib import Path
import re
import subprocess
import sys

from .common import (HERE, REPO, canonical, digest, git, identity, load, loads, local,
                     require, safe_output, sha, validate_edges, write, MAX_ROW)
from ..opica_composition.inventory import expression_hash, validate_telescope

def source_inventory(stage,*,repo=REPO):
    files = {}
    tracked = git("ls-tree", "-r", "-z", "HEAD",repo=repo)
    for entry in tracked.split(b"\0"):
        if not entry:
            continue
        attrs, path = entry.decode().split("\t", 1)
        mode, kind, blob = attrs.split()
        if kind == "blob" and path.endswith(".lean"):
            module = path[:-5].replace("/", ".")
            if local(module):
                require(mode == "100644", "unexpected mathematical file mode")
                files[module] = {"path": path, "git_blob": blob,
                                 "source_sha256": sha(repo / path)}
    effective = {}
    for module, row in sorted(files.items()):
        path = stage / row["path"]
        if path.is_file() and not path.is_symlink():
            effective[module] = {**row, "effective_sha256": sha(path),
                "disposition": "EXACT" if sha(path) == row["source_sha256"] else "COMPATIBILITY_OVERLAY"}
        else:
            from .scope_contract import policy
            excluded=module in policy()["excluded_modules"]
            effective[module] = {**row, "effective_sha256": None, "disposition": "EXCLUDED_SEPARATE_EPOCH" if excluded else "UNEXPECTED_MISSING"}
    if stage.resolve()!=repo.resolve():
        from .scope_contract import validate_inventory
        validate_inventory(effective)
    return effective

def checked_modules(modules):
    require(modules and len(modules) == len(set(modules)), "empty/duplicate module request")
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", m) and local(m) for m in modules),
            "unsupported module spelling")
    return sorted(modules)

def run(stage, command, log, timeout):
    # Retire the entire process group on resource stop; keep the raw log.
    from .resource_guard import remaining,stop_reason
    timeout=remaining(timeout)
    with log.open("xb") as stream:
        reason=stop_reason(stage,log) if timeout else "JOB_DEADLINE"
        if reason:
            stream.write(("\nR7_RESOURCE_"+reason+"\n").encode())
            return 124
        proc=subprocess.Popen(command,cwd=stage,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
        deadline=time.monotonic()+timeout
        try:
            while proc.poll() is None:
                reason=stop_reason(stage,log)
                if reason or time.monotonic()>=deadline:
                    try:os.killpg(proc.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    proc.wait()
                    stream.write(("\nR7_RESOURCE_"+(reason or "TIMEOUT")+"\n").encode())
                    return 124
                time.sleep(1)
            return proc.returncode
        except BaseException:
            if proc.poll() is None:
                try:os.killpg(proc.pid,signal.SIGKILL)
                except ProcessLookupError:pass
            proc.wait()
            raise

def bounded_log_lines(stream):
    # Fail the affected export rather than allocating an unbounded diagnostic.
    # The raw file remains available for investigation.
    while line:=stream.readline(MAX_ROW+64):
        require(len(line)<MAX_ROW+64 and line.endswith(b"\n"),"incomplete or oversized compiler log row")
        yield line

def parse_log(log, out, expected, root_lane):
    edge_path, type_path, fail_path = (out / p for p in ("edges.jsonl", "types.jsonl", "type-failures.jsonl"))
    seen, types, failures, end, n, incomplete = set(), set(), set(), None, 0, 0
    with edge_path.open("xb") as edges, type_path.open("xb") as atlas, fail_path.open("xb") as rejected:
        with log.open("rb") as stream:
            for line in bounded_log_lines(stream):
                tag, sep, body = line.partition(b"\t")
                if not sep or tag not in {b"R7_EDGE", b"R7_TYPE", b"R7_TYPE_FAILURE", b"R7_END", b"R7_ROOT_END"}:
                    continue
                require(len(body) <= MAX_ROW, "compiler row exceeds budget")
                row = loads(body)
                if tag == b"R7_EDGE":
                    validate_edges(row)
                    key = (row["name"], row["module"])
                    require(key not in seen, "duplicate compiler identity")
                    seen.add(key); n += 1
                    incomplete += int(not row["value_complete"])
                    require(root_lane or row["module"] in expected, "unexpected module row")
                    edges.write(canonical(row))
                elif tag == b"R7_TYPE":
                    key = (row["name"], row["module"])
                    require(key not in types and key not in failures, "duplicate type result")
                    row["type_sha256"] = expression_hash(row["type_expression"])
                    validate_telescope(row["type_expression"], row["outer_telescope"])
                    raw=canonical(row)
                    if len(raw)>MAX_ROW:
                        failures.add(key);rejected.write(canonical({"name":row["name"],"module":row["module"],"reason":"FINAL_SERIALIZED_ROW_TOO_LARGE"}))
                    else:types.add(key);atlas.write(raw)
                elif tag == b"R7_TYPE_FAILURE":
                    key = (row["name"], row["module"])
                    require(key not in types and key not in failures, "duplicate failed type result")
                    failures.add(key); rejected.write(canonical(row))
                else:
                    require(end is None, "duplicate terminal compiler marker")
                    end = row
    require(end is not None and end["count"] == n, "incomplete compiler population")
    require((types | failures) <= seen, "type result not in compiler census")
    if root_lane:
        require({tuple(x) for x in end["roots"]} == set(expected), "root request identity differs")
        extras=[tuple(x) for x in end.get("extra_types",[])]
        require(len(extras)==len(set(extras)) and not (set(extras)&set(expected)),"extra type denominator differs")
        require(types | failures == set(expected)|set(extras), "root type inventory differs")
    else:
        require(set(end["modules"]) == set(expected) and end["with_types"] is True,
                "compiler module request differs")
        # Check public theorem denominator independently of the exported type stream.
        from .common import rows
        wanted = {(r["name"], r["module"]) for r in rows(edge_path)
                  if r["kind"] == "THEOREM" and r["public"]}
        require(wanted == types | failures, "unaccounted public theorem")
    return {"declarations": n, "types": len(types), "type_failures": len(failures), "uninspectable_values": incomplete,
            "products": {p.name: sha(p) for p in (edge_path,type_path,fail_path)}}

def batch(stage, out, modules, roots=None, *, deadline=None, calibration=False, frontier_types=0,support_names=None):
    out.mkdir()
    if calibration and "Calibration" in modules:
        ordinary=[m for m in modules if m!="Calibration"]
        modules=sorted((checked_modules(ordinary) if ordinary else [])+["Calibration"])
    else:modules=checked_modules(modules)
    def cap(limit,reserve=60):
        return limit if deadline is None else min(limit,max(1,int(deadline-time.monotonic()-reserve)))
    if deadline is not None and deadline-time.monotonic()<120:
        return {"status":"DEADLINE_NOT_RUN","modules":modules}
    ordinary=[m for m in modules if m!="Calibration"]
    if ordinary and run(stage, ["lake", "build", *ordinary], out / "build.log", cap(12000 if roots is not None else 5400,120)):
        return {"status": "BLOCKED_BUILD_OR_RESOURCE", "modules": modules}
    driver = out / "Driver.lean"
    with driver.open("x", encoding="utf-8") as s:
        s.write("import UnifiedExport\n")
        s.write("".join("import " + m + "\n" for m in modules))
        s.write("set_option maxHeartbeats 0\nset_option maxRecDepth 4096\n")
        if roots is None:
            s.write("run_cmd OPICAUnifiedR7.exportModules #[" + ", ".join(json.dumps(m) for m in modules) + "] true\n")
        else:
            s.write("run_cmd OPICAUnifiedR7.exportRootClosure #[" +
                    ", ".join("(" + json.dumps(n) + ", " + json.dumps(m) + ")" for n,m in roots) + "] " + ("true" if calibration else "false") + " #[" +
                    ", ".join(json.dumps(n) for n in (support_names if support_names is not None else load(HERE/"LOGICAL_SUPPORT.json")["names"] if frontier_types else []))+
                    "] "+str(frontier_types)+"\n")
    code = run(stage, ["lake","env","lean","-R",str(out),str(driver)], out / "compiler.log", cap(5400 if roots is not None else 2400))
    if code:
        return {"status":"BLOCKED_EXPORT_OR_RESOURCE", "modules":modules, "exit":code}
    try:
        parsed = parse_log(out / "compiler.log", out, modules if roots is None else roots, roots is not None)
    except (ValueError,KeyError,TypeError,RuntimeError) as error:
        return {"status":"BLOCKED_EXPORT_VALIDATION","modules":modules,"reason":str(error)[:1200]}
    return {"status":"COMPLETE" if parsed["type_failures"] == 0 and parsed["uninspectable_values"] == 0 else "PARTIAL_TYPE_FAILURES",
            "modules":modules, **parsed}

def closure_batch(stage, out, modules, timeout):
    out.mkdir()
    modules = checked_modules(modules)
    driver=out/"ClosureDriver.lean"
    driver.write_text("import UnifiedExport\n"+"".join("import "+m+"\n" for m in modules)
        +"set_option maxHeartbeats 0\nset_option maxRecDepth 4096\n"
        +"run_cmd OPICAUnifiedR7.exportModuleClosure #["+ ", ".join(json.dumps(m) for m in modules)+"]\n",
        encoding="utf-8")
    code=run(stage,["lake","env","lean","-R",str(out),str(driver)],out/"compiler.log",timeout)
    if code:
        return {"status":"BLOCKED_EXPORT_OR_RESOURCE","modules":modules,"exit":code}
    edge_path=out/"edges.jsonl"; seen=set(); local_count=0; incomplete=0; marker=None
    with edge_path.open("xb") as dest,(out/"compiler.log").open("rb") as log:
        for line in bounded_log_lines(log):
            tag,_,body=line.partition(b"\t")
            if tag not in {b"R7_EDGE",b"R7_CLOSURE_END"}:continue
            require(len(body)<=MAX_ROW,"oversize closure row")
            row=loads(body)
            if tag==b"R7_CLOSURE_END":
                require(marker is None,"duplicate closure marker");marker=row;continue
            validate_edges(row)
            require(row["name"] not in seen,"ambiguous compiler name in closure")
            seen.add(row["name"]);local_count+=int(row["module"] in modules)
            incomplete+=int(not row["value_complete"]);dest.write(canonical(row))
    require(marker is not None and set(marker["modules"])==set(modules)
            and marker["count"]==len(seen) and marker["local_count"]==local_count,
            "closure census disagrees")
    return {"status":"COMPLETE" if incomplete==0 else "PARTIAL_VALUES","modules":modules,
            "declarations":len(seen),"local_declarations":local_count,
            "uninspectable_values":incomplete,"products":{"edges.jsonl":sha(edge_path)}}

def closure_partition(stage,out,modules,timeout,group_size=48):
    """Never import an entire compiler partition into one Lean process."""
    import sqlite3,gzip,shutil
    from .common import rows
    out.mkdir();deadline=time.monotonic()+timeout
    db=sqlite3.connect(out/"union.sqlite");db.execute("CREATE TABLE row(name TEXT PRIMARY KEY,raw BLOB NOT NULL)")
    records=[]
    try:
        for i in range(0,len(modules),group_size):
            group=sorted(modules[i:i+group_size]);label=f"closure-{i//group_size:04d}"
            if time.monotonic()+120>=deadline:
                records.append({"label":label,"modules":group,"status":"DEADLINE_NOT_RUN"});continue
            dest=out/label
            try:
                r=closure_batch(stage,dest,group,min(3600,max(1,int(deadline-time.monotonic()-60))))
                if r["status"] in {"COMPLETE","PARTIAL_VALUES"}:
                    with db:
                        for row in rows(dest/"edges.jsonl"):
                            raw=canonical(row);old=db.execute("SELECT raw FROM row WHERE name=?",(row["name"],)).fetchone()
                            require(old is None or old[0]==raw,"conflicting closure batch identity")
                            if old is None:db.execute("INSERT INTO row VALUES(?,?)",(row["name"],raw))
                records.append({"label":label,**r})
                for name in ("compiler.log","edges.jsonl"):
                    raw=dest/name
                    if not raw.is_file():continue
                    archive=dest/(name+".gz")
                    with raw.open("rb") as src,gzip.open(archive,"wb",compresslevel=1) as target:shutil.copyfileobj(src,target,1<<20)
                    records[-1].setdefault("retained_raw",{})[name]={"sha256":sha(raw),"gzip_sha256":sha(archive)}
                    raw.unlink()
            except (ValueError,OSError,KeyError,RuntimeError) as exc:
                records.append({"label":label,"modules":group,"status":"BLOCKED_CLOSURE_VALIDATION","reason":str(exc)[:1000]})
        edge=out/"edges.jsonl"
        with edge.open("xb") as stream:
            for raw, in db.execute("SELECT raw FROM row ORDER BY name"):stream.write(raw)
        n=db.execute("SELECT COUNT(*) FROM row").fetchone()[0]
        return {"status":"COMPLETE" if records and all(r["status"]=="COMPLETE" for r in records) else "PARTIAL_VALUES",
                "modules":modules,"groups":records,"count":n,"products":{"edges.jsonl":sha(edge)}}
    finally:
        db.close();(out/"union.sqlite").unlink()

def print_compiler_diagnostic(log):
    """Report actual errors immediately; retain the complete raw log in the artifact."""
    if not log.is_file():
        return
    from collections import deque
    tail=deque(maxlen=18);count=0;context=0
    with log.open("r",encoding="utf-8",errors="replace") as stream:
        for line in stream:
            line=line.rstrip()
            tail.append(line[:1200])
            if line.startswith("error:") and count<24:
                count+=1;context=7
            if context:
                print("R7_COMPILER_DIAGNOSTIC | "+line[:1200],flush=True);context-=1
    if not count:
        for line in tail:print("R7_COMPILER_LOG_TAIL | "+line,flush=True)

def proposition_export(stage,out,driver_dir,objects,selected=None):
    from .provider_registry import proposition_modules
    modules=proposition_modules()
    wanted=sorted(m["root"] for m in modules.values() if selected is None or m["name"] in selected)
    out.mkdir();records=[];accepted=[]
    from .common import MAX_ROW
    for name,m in sorted(modules.items()):
        if m["root"] not in wanted:continue
        dest=out/name;dest.mkdir()
        result={"module":name,"root":m["root"],"status":"BLOCKED"}
        try:
            source=REPO/m["path"];copy=driver_dir/(name+".lean")
            copy.write_bytes(source.read_bytes())
            require(run(stage,["lake","build",*m["imports"]],dest/"imports.log",15000)==0,"proposition imports blocked")
            require(run(stage,["lake","env","lean","-R",str(driver_dir),"-o",str(objects/(name+".olean")),str(copy)],dest/"build.log",600)==0,"proposition build blocked")
            driver=dest/"Propositions.lean"
            driver.write_text("import UnifiedExport\nimport "+name+"\nrun_cmd OPICAUnifiedR7.exportPropositions #["+json.dumps(m["root"])+"]\n",encoding="utf-8")
            require(run(stage,["lake","env","lean","-R",str(dest),str(driver)],dest/"compiler.log",600)==0,"proposition export blocked")
            values=[];ends=[]
            with (dest/"compiler.log").open("rb") as log:
                for line in bounded_log_lines(log):
                    tag,_,body=line.partition(b"\t")
                    if tag==b"R7_PROPOSITION":values.append(loads(body))
                    elif tag==b"R7_PROPOSITION_END":ends.append(loads(body))
            require(len(values)==1 and ends==[[m["root"]]],"incomplete proposition receipt")
            row=values[0];require(row["name"]==m["root"] and row["module"]==name,"wrong proposition identity")
            row["type_sha256"]=expression_hash(row["type_expression"])
            require(len(canonical(row))<=MAX_ROW,"oversized final proposition")
            write(dest/"row.json",row);accepted.append(row)
            result.update({"status":"COMPLETE","source_sha256":sha(source),"row_sha256":sha(dest/"row.json")})
        except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError) as exc:
            result["reason"]=str(exc)[:1200]
            for log in (dest/"imports.log",dest/"build.log",dest/"compiler.log"):
                print_compiler_diagnostic(log)
        records.append(result)
        write(dest/"receipt.json",result)
    output=out/"propositions.jsonl"
    with output.open("xb") as f:
        for r in sorted(accepted,key=lambda r:r["name"]):f.write(canonical(r))
    return {"status":"COMPLETE" if len(accepted)==len(wanted) and bool(wanted) else "PARTIAL_PROPOSITION_EXPORT",
            "wanted":wanted,"received":sorted(r["name"] for r in accepted),"sha256":sha(output),"records":records}

def root_requests(lane):
    root_data=load(HERE/"ROOTS.json")["roots"]
    if lane=="frontier":
        target_policy=load(HERE/"TARGETS.json")["targets"]
        wanted={r["root"] for r in target_policy if r["id"] in load(HERE/"SEARCH_BUDGETS.json")["frontier_targets"]}
        # Small root-first proof frontier; includes direct supplier/support
        # roots without pretending to cover the full local theorem census.
        root_data=[r for r in root_data if r["declaration"] in wanted or r["role"]=="RESEARCH_BASELINE" and r["source"]=="attributed-arithmetic" or r["id"] in {"N5","N6","N10","N11","N12-windows","D3-growth","G08","G13"}]
    return [(r["declaration"],r["module"]) for r in root_data]

def export(stage, stage_receipt, out, lane, groups, resume=None):
    stage = stage.resolve()
    out = safe_output(out)
    source = load(stage_receipt)
    ident = identity()
    require(source["head"] == ident["head"] and source["tree"] == ident["tree"]
            and source["schema"] == "NATIVE_RATE_TRANSFER_FRONTIER_V1",
            "stage receipt belongs to another source")
    require((stage/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.35.0","wrong compiler epoch")
    packages = load(stage/"lake-manifest.json")["packages"]
    require([x["rev"] for x in packages if x["name"]=="mathlib"]==["56a005855ea17e0b0958f73ec801ae140b0a1679"], "wrong Mathlib epoch")
    compiler = subprocess.check_output(["lake","env","lean","--version"], cwd=stage, text=True).strip()
    require("version 4.35.0," in compiler, "wrong actual compiler")
    inventory = source_inventory(stage)
    write(out/"source-coverage.json", inventory)
    epoch = {"schema":"OPICA_R7_EFFECTIVE_EPOCH_V1",**ident,"compiler":compiler,"execution_contract":"OPICA_R8_EXECUTION_V1",
             "package_lock_sha256":sha(stage/"lake-manifest.json"),"stage_receipt_sha256":sha(stage_receipt),
             "effective_source_digest":digest(source["files"]),
             "run":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
             "exporter_sha256":sha(REPO/"verification/opica-round7/UnifiedExport.lean"),
             "codec_sha256":sha(stage/"Zeta23/RHRC/OpicaTypeExprExport.lean")}
    write(out/"epoch.json",epoch)
    from .checkpoint import continuation,recover
    prior=continuation(resume,epoch,inventory) if resume else None
    if prior and load(prior/"epoch.json")!=epoch:
        write(out/"CHECKPOINT_LINEAGE.json",load(prior.parent/"CHECKPOINT_AUTHORIZATION.json"))
    elif prior and (prior/"CHECKPOINT_LINEAGE.json").is_file():
        write(out/"CHECKPOINT_LINEAGE.json",load(prior/"CHECKPOINT_LINEAGE.json"))
    def perform(label,modules,roots=None,*,deadline):
        saved=recover(prior,out/label,label,modules,roots) if prior else None
        if saved is not None:return saved
        result={"batch":label,**batch(stage,out/label,modules,roots,deadline=deadline,frontier_types=(128 if lane=="frontier" else 32) if roots is not None else 0)}
        if roots is not None:result["requested_roots"]=[list(x) for x in roots]
        log=out/label/"compiler.log"
        if log.is_file():result["compiler_log_sha256"]=sha(log)
        if (out/label).is_dir():
            from .transport import seal
            seal(out/label)
            result["transport_sha256"]=sha(out/label/"TRANSPORT_MANIFEST.json")
        return result
    verifier = REPO/"verification/opica-round7/UnifiedExport.lean"
    driver_dir = out/"audit-tool";driver_dir.mkdir()
    export_copy=driver_dir/"UnifiedExport.lean";export_copy.write_bytes(verifier.read_bytes())
    objects=stage/".lake/build/lib/lean";objects.mkdir(parents=True,exist_ok=True)
    require(run(stage,["lake","build","Zeta23.RHRC.OpicaTypeExprExport"],out/"codec-build.log",1800)==0,"type codec build failed")
    require(run(stage,["lake","env","lean","-R",str(driver_dir),"-o",str(objects/"UnifiedExport.olean"),str(export_copy)],out/"exporter-build.log",600)==0,"unified exporter compilation failed")
    result = []
    closure=None
    propositions=None
    from .resource_guard import remaining
    deadline=time.monotonic()+remaining(min(float(os.environ.get("R7_EXPORT_SECONDS","17400")),load(HERE/"SEARCH_BUDGETS.json")["export_seconds"]))
    if lane=="propositions":
        propositions=proposition_export(stage,out/"propositions",driver_dir,objects)
    elif lane in {"roots","frontier"}:
        requested=root_requests(lane)
        for i in range(0,len(requested),8):
            group=requested[i:i+8];label=f"batch-{i//8:05d}"
            record=perform(label,sorted({m for _,m in group}),group,deadline=deadline-1500)
            result.append(record);write(out/f"receipt-{i//8:05d}.json",record)
        propositions={"status":"SEPARATE_PROPOSITION_LANE"}
    else:
        index=int(lane)
        require(0 <= index < groups,"invalid census lane")
        selected=[m for i,m in enumerate(sorted(inventory)) if i%groups==index]
        absent=[m for m in selected if inventory[m]["effective_sha256"] is None]
        for m in absent:
            result.append({"batch":None,"status":inventory[m]["disposition"],"modules":[m]})
        present=[m for m in selected if m not in absent]
        size=load(HERE/"SEARCH_BUDGETS.json")["type_batch_modules"]
        for i in range(0,len(present),size):
            label=f"batch-{i//size:05d}"
            group=present[i:i+size]
            if time.monotonic()+600>=deadline-1200:
                result.append({"batch":None,"status":"DEADLINE_NOT_RUN","modules":group})
            else:
                result.append(perform(label,group,deadline=deadline-1200))
            write(out/f"receipt-{i//size:05d}.json",result[-1])
        built=sorted(m for b in result if b["status"] in {"COMPLETE","PARTIAL_TYPE_FAILURES"}
                     for m in b["modules"])
        if built and time.monotonic()+60<deadline:
            try:
                closure=closure_partition(stage,out/"closure",built,max(1,int(deadline-time.monotonic())))
            except (ValueError,KeyError,RuntimeError) as error:
                closure={"status":"BLOCKED_CLOSURE_VALIDATION","modules":built,"reason":str(error)[:1200]}
        else:
            closure={"status":"DEADLINE_OR_NO_BUILT_MODULES","modules":built}
    write(out/"lane.json",{"schema":"OPICA_R7_COMPILER_LANE_V1","epoch":epoch,"lane":lane,"groups":groups,
                          "batches":result,"closure":closure,"propositions":propositions,"complete":(propositions["status"]=="COMPLETE" if lane=="propositions" else
                           bool(result) and all(x["status"] in {"COMPLETE","EXCLUDED_SEPARATE_EPOCH"} for x in result) and
                           (lane in {"roots","frontier"} or closure["status"]=="COMPLETE")),
                          "proof_acceptance":False})

def main():
    p=argparse.ArgumentParser();p.add_argument("stage",type=Path);p.add_argument("stage_receipt",type=Path)
    p.add_argument("out",type=Path);p.add_argument("lane");p.add_argument("--groups",type=int,default=4)
    p.add_argument("--resume",type=Path,help="reparse completed batches from the same source/run/attempt; never reuse across epochs")
    a=p.parse_args();export(a.stage,a.stage_receipt,a.out,a.lane,a.groups,a.resume)

if __name__=="__main__":main()
