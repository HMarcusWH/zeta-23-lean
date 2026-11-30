"""Authenticate immutable historical proof artifacts without rebinding their epoch."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import zipfile
from .common import HERE, REPO, load, loads, require, safe_output, sha, write, rows, AXIOMS, EDGES, validate_edges

COMPACT_ROOTS = (
    "Zeta23.RHReference.compact_literal_eventual_upper",
    "Zeta23.RHReference.compact_literal_windows",
    "Zeta23.RHReference.displacement_le_of_cofinal_energy_upper",
    "Zeta23.RHReference.riemannHypothesis_compact_windows",
    "Zeta23.RHReference.riemannHypothesis_compact_displacement",
)
MAX_UNPACKED = 12 * 1024**3
MAX_MEMBER = 2 * 1024**3

def safe_zip(archive, dest):
    """Verify the inventory before writing; stream members to fresh regular paths."""
    dest.mkdir()
    with zipfile.ZipFile(archive) as z:
        members = z.infolist()
        require(0 < len(members) <= 10000, "invalid ZIP inventory size")
        names, total = set(), 0
        for m in members:
            name=m.filename.rstrip("/")
            parts=PurePosixPath(name).parts
            require(name and not name.startswith("/") and not "\\" in name
                    and all(x not in {"",".",".."} for x in name.split("/"))
                    and PurePosixPath(name).as_posix()==name and len(name)<=1024
                    and all(len(x)<=255 for x in parts), "unsafe ZIP path")
            mode=(m.external_attr >> 16) & 0xffff
            require(not stat.S_ISLNK(mode) and (stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR)),
                    "unsafe ZIP object")
            require(name not in names, "duplicate ZIP member")
            names.add(name)
            total += m.file_size
            require(m.file_size <= MAX_MEMBER and total <= MAX_UNPACKED, "ZIP resource limit")
        for m in members:
            target=dest/m.filename
            if m.is_dir():
                target.mkdir(parents=True,exist_ok=True)
            else:
                target.parent.mkdir(parents=True,exist_ok=True)
                with z.open(m) as src, target.open("xb") as out:
                    shutil.copyfileobj(src,out,1<<20)

def verify_root(audit, root, schema):
    data=load(audit/f"{root}.json")
    strict=schema=="STRICT_STEP4_ROOT_V1"
    require((data.get("has_edges") is True if strict else data.get("schema")==schema and data.get("complete_structural_edges") is True)
            and data["root"]==root and set(data["axioms"])<=AXIOMS,
            "historical root contract differs")
    graph={}
    edge_path=audit/f"{root}.edges.jsonl"
    for row in rows(edge_path):
        validate_edges(row,compiler=False)
        require(row["name"] not in graph,"duplicate historical declaration")
        graph[row["name"]]=row
    require(root in graph and len(graph)==data["count"] and graph[root]["module"]==data.get("module",graph[root]["module"]),
            "historical closure count/origin differs")
    require(set(data["required"])<=graph.keys() and set(data.get("forbidden",[])).isdisjoint(graph)
            and set(data["direct"])<=set(graph[root]["value_refs"]),"historical dependency policy differs")
    if data["exact_rh"]:
        require(data["type"]=="RiemannHypothesis","historical stock target differs")
    seen,pending={root},[root]
    while pending:
        n=pending.pop()
        for key in EDGES:
            for child in graph[n][key]:
                require(child in graph,"missing historical dependency")
                if child not in seen:
                    seen.add(child);pending.append(child)
    require(seen==graph.keys(),"extraneous historical dependencies")
    return {"count":len(graph),"receipt_sha256":sha(audit/f"{root}.json"),
            "edges_sha256":sha(edge_path)}

def gh_json(path):
    return loads(subprocess.check_output(["gh","api",path]))

def collect(out):
    out=safe_output(out)
    catalog=load(HERE/"RECEIPTS.json")
    results=[]
    repo="HMarcusWH/zeta-23-lean"
    for spec in catalog["artifacts"]:
        label=spec["kind"]
        item={"kind":label,"spec":spec,"authority":"HISTORICAL_ONLY_NOT_CURRENT_EPOCH"}
        archive=out/f'{spec["id"]}.zip'
        dest=out/label
        try:
            meta=gh_json(f'repos/{repo}/actions/artifacts/{spec["id"]}')
            run=gh_json(f'repos/{repo}/actions/runs/{spec["run"]}/attempts/{spec["attempt"]}')
            require(meta["id"]==spec["id"] and not meta["expired"] and
                    meta["workflow_run"]["id"]==spec["run"] and
                    meta["workflow_run"]["head_sha"]==spec["head"] and
                    meta["digest"]=="sha256:"+spec["sha256"],"artifact metadata drift")
            require(run["head_sha"]==spec["head"] and run["run_attempt"]==spec["attempt"]
                    and run["conclusion"]=="success","historical run identity or conclusion differs")
            with archive.open("xb") as stream:
                subprocess.run(["gh","api",f'repos/{repo}/actions/artifacts/{spec["id"]}/zip'],
                               stdout=stream,check=True,timeout=900)
            require(sha(archive)==spec["sha256"],"artifact ZIP digest differs")
            safe_zip(archive,dest)
            if label.startswith("native-") and not label.endswith("-aggregate"):
                route,phase=label.split("-")[1:]
                job=load(dest/"job.json");src=load(dest/"frontier-source.json")
                require(job["schema"]=="NATIVE_THREE_PROOF_PHASE_V1" and job["route"]==route and job["phase"]==phase
                    and job["result"]=="PASS" and job["head"]==src["head"]==spec["head"] and job["tree"]==src["tree"]==spec["tree"]
                    and str(job["run"])==str(spec["run"]) and str(job["attempt"])==str(spec["attempt"]),"native historical job identity differs")
                present={x.relative_to(dest).as_posix():sha(x) for x in dest.rglob("*") if x.is_file() and x!=dest/"job.json"}
                require(job["files"]==present and job["source"]==sha(dest/"frontier-source.json"),"native historical manifest differs")
                if phase in {"common","independent"}:
                    item["audit_inventory"]={k:v for k,v in present.items() if k.startswith("audit/")}
                    require(bool(item["audit_inventory"]),"native historical audit missing")
                item.update({"job_sha256":sha(dest/"job.json"),"source_receipt_sha256":sha(dest/"frontier-source.json"),"stage":job["stage"]})
            elif label.startswith("native-") and label.endswith("-aggregate"):
                packet=load(dest/"review-packet.json");route=label.split("-")[1]
                require(packet["schema"]=="NATIVE_THREE_PROOF_REVIEW_V1" and packet["route"]==route and packet["formal_validation"]=="PASS"
                        and packet["project_admission"]=="PENDING" and packet["head"]==spec["head"] and packet["tree"]==spec["tree"]
                        and str(packet["run"])==str(spec["run"]) and str(packet["attempt"])==str(spec["attempt"]),"native historical review differs")
                item.update({"packet":packet,"packet_sha256":sha(dest/"review-packet.json")})
            elif label.startswith(("compact-","strict-")) and not label.endswith("-aggregate"):
                job=load(dest/"job.json"); src=load(dest/"source.json")
                require(job["result"]=="PASS" and job["head"]==src["head"]==spec["head"]
                        and job["tree"]==src["tree"]==spec["tree"]
                        and str(job["run"])==str(spec["run"]) and str(job["attempt"])==str(spec["attempt"]),
                        "historical compact job mismatch")
                present={x.relative_to(dest).as_posix():sha(x) for x in dest.rglob("*")
                         if x.is_file() and x != dest/"job.json"}
                require(present==job["files"],"historical job file hash mismatch")
                if label in {"compact-common","compact-independent"}:
                    item["roots"]={root:verify_root(dest/"audit",root,"COMPACT_WINDOW_AUDIT_V1") for root in COMPACT_ROOTS}
                elif label in {"strict-common","strict-independent"}:
                    root="Zeta23.RHReference.riemannHypothesis_compact_literal_ramp_candidate"
                    item["roots"]={root:verify_root(dest/"audit",root,"STRICT_STEP4_ROOT_V1")}
                elif "alternate" in label:
                    log=(dest/"alternate.log") if label=="strict-alternate" else (dest/(label.removeprefix("compact-alternate-")+"-comparator.log"))
                    s=log.read_text(errors="replace")
                    require("Running nanoda kernel on solution" in s and "Your solution is okay!" in s,"historical alternate kernel marker missing")
                    item["alternate_log_sha256"]=sha(log)
                item["job_sha256"]=sha(dest/"job.json")
                item["source_receipt_sha256"]=sha(dest/"source.json")
            elif label=="generalized-stock":
                src=load(dest/"source.json")
                require(src["head"]==spec["head"] and src["tree"]==spec["tree"]
                        and str(src["run"])==str(spec["run"]) and str(src["attempt"])==str(spec["attempt"]),
                        "historical generalized source mismatch")
                require((dest/"source.json").read_bytes()==(dest/"source-after.json").read_bytes(),
                        "generalized source changed")
                masters=load(REPO/"verification/master-paper/ROOTS.json")["roots"]
                require({x.name.removesuffix(".edges.jsonl") for x in (dest/"audit").glob("*.edges.jsonl")}
                        == {x["declaration"] for x in masters},"generalized root inventory mismatch")
                item["roots"]={x["declaration"]:verify_root(dest/"audit",x["declaration"],
                               "NATIVE_THREE_PROOF_AUDIT_V1") for x in masters}
                item["source_receipt_sha256"]=sha(dest/"source.json")
            else:
                packets=list(dest.glob("*.json"))
                require(len(packets)==1,"aggregate packet inventory differs")
                packet=load(packets[0]);strict=label=="strict-aggregate"
                require(packet["schema"]==("STRICT_STEP4_REVIEW_PACKET_V1" if strict else "COMPACT_WINDOW_REVIEW_PACKET_V1")
                        and packet["head"]==spec["head"] and packet["tree"]==spec["tree"]
                        and str(packet["run"])==str(spec["run"]) and str(packet["attempt"])==str(spec["attempt"])
                        and (packet.get("disposition")=="READY_FOR_MANUAL_STRICT_CANDIDATE_REVIEW" if strict else packet.get("formal_validation")=="PASS"),"aggregate differs")
                item["packet_sha256"]=sha(packets[0]);item["packet"]=packet
            item["status"]="AUTHENTICATED_HISTORICAL"
        except (OSError,ValueError,KeyError,zipfile.BadZipFile,subprocess.SubprocessError) as exc:
            item["status"]="BLOCKED_OR_REJECTED"
            item["reason"]=str(exc)[:1500]
        results.append(item)
        if dest.is_dir(): shutil.rmtree(dest)
    by={x["kind"]:x for x in results}
    a,b=by["compact-common"],by["compact-independent"]
    agree=(a["status"]==b["status"]=="AUTHENTICATED_HISTORICAL"
           and a["roots"]==b["roots"] and a["source_receipt_sha256"]==b["source_receipt_sha256"])
    a,b=by["strict-common"],by["strict-independent"]
    strict_agree=(a["status"]==b["status"]=="AUTHENTICATED_HISTORICAL" and a["roots"]==b["roots"] and a["source_receipt_sha256"]==b["source_receipt_sha256"])
    packet_checks={}
    required_roles={"strict-aggregate":("strict-","per_gate_receipts",{"source","perron","native","arithmetic","common","independent","checker","alternate"}),
                    "compact-aggregate":("compact-","jobs",{"source","common","independent","alternate-windows","alternate-displacement"})}
    for route in ("windows","displacement"):
        required_roles["native-"+route+"-aggregate"]=("native-"+route+"-","phases",{"source","common","independent","alternate"})
    for name,(prefix,key,roles) in required_roles.items():
        p=by[name].get("packet",{}).get(key,{})
        packet_checks[name]=set(p)==roles and all(by[prefix+role].get("status")=="AUTHENTICATED_HISTORICAL" and p[role]==by[prefix+role].get("job_sha256") for role in roles)
        if prefix.startswith("native-"):
            common,independent=by[prefix+"common"],by[prefix+"independent"]
            packet_checks[name]=packet_checks[name] and common.get("audit_inventory")==independent.get("audit_inventory") and len({by[prefix+r].get("stage") for r in roles})==4
    write(out/"RECEIPT_COMPATIBILITY.json",{"schema":"OPICA_R7_RECEIPT_COMPATIBILITY_V1",
          "results":results,"compact_independent_edges_equal":agree,"strict_independent_edges_equal":strict_agree,"aggregate_receipt_links":packet_checks,
          "current_epoch_reuse":"REQUIRES_EFFECTIVE_SOURCE_AND_COMPILER_OBJECT_AUTHENTICATION",
          "complete":agree and strict_agree and all(packet_checks.values()) and all(x["status"]=="AUTHENTICATED_HISTORICAL" for x in results)})
    # The original ZIPs are durable transport candidates. Duplicate expanded
    # copies are unnecessary after hashing; preserve the exact raw ZIP bytes.
    for spec in catalog["artifacts"]:
        dest=out/spec["kind"]
        if dest.is_dir(): shutil.rmtree(dest)

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("out",type=Path);collect(ap.parse_args().out)
