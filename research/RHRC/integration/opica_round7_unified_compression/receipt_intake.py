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
    require(data["schema"]==schema and data["root"]==root
            and data["complete_structural_edges"] is True and set(data["axioms"])<=AXIOMS,
            "historical root contract differs")
    graph={}
    edge_path=audit/f"{root}.edges.jsonl"
    for row in rows(edge_path):
        validate_edges(row,compiler=False)
        require(row["name"] not in graph,"duplicate historical declaration")
        graph[row["name"]]=row
    require(root in graph and len(graph)==data["count"] and graph[root]["module"]==data.get("module",graph[root]["module"]),
            "historical closure count/origin differs")
    require(set(data["required"])<=graph.keys() and set(data["forbidden"]).isdisjoint(graph)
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
            if label in {"compact-common","compact-independent"}:
                job=load(dest/"job.json"); src=load(dest/"source.json")
                require(job["result"]=="PASS" and job["head"]==src["head"]==spec["head"]
                        and job["tree"]==src["tree"]==spec["tree"]
                        and str(job["run"])==str(spec["run"]) and str(job["attempt"])==str(spec["attempt"]),
                        "historical compact job mismatch")
                present={x.relative_to(dest).as_posix():sha(x) for x in dest.rglob("*")
                         if x.is_file() and x != dest/"job.json"}
                require(present==job["files"],"historical job file hash mismatch")
                item["roots"]={root:verify_root(dest/"audit",root,"COMPACT_WINDOW_AUDIT_V1")
                               for root in COMPACT_ROOTS}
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
                packet=load(dest/"review-packet.json")
                require(packet["schema"]=="COMPACT_WINDOW_REVIEW_PACKET_V1"
                        and packet["head"]==spec["head"] and packet["tree"]==spec["tree"]
                        and str(packet["run"])==str(spec["run"]) and str(packet["attempt"])==str(spec["attempt"])
                        and packet["formal_validation"]=="PASS","compact aggregate differs")
                item["packet_sha256"]=sha(dest/"review-packet.json")
            item["status"]="AUTHENTICATED_HISTORICAL"
        except (OSError,ValueError,KeyError,zipfile.BadZipFile,subprocess.SubprocessError) as exc:
            item["status"]="BLOCKED_OR_REJECTED"
            item["reason"]=str(exc)[:1500]
        results.append(item)
    by={x["kind"]:x for x in results}
    a,b=by["compact-common"],by["compact-independent"]
    agree=(a["status"]==b["status"]=="AUTHENTICATED_HISTORICAL"
           and a["roots"]==b["roots"] and a["source_receipt_sha256"]==b["source_receipt_sha256"])
    write(out/"RECEIPT_COMPATIBILITY.json",{"schema":"OPICA_R7_RECEIPT_COMPATIBILITY_V1",
          "results":results,"compact_independent_edges_equal":agree,
          "current_epoch_reuse":"REQUIRES_EFFECTIVE_SOURCE_AND_COMPILER_OBJECT_AUTHENTICATION",
          "complete":agree and all(x["status"]=="AUTHENTICATED_HISTORICAL" for x in results)})
    # The original ZIPs are durable transport candidates. Duplicate expanded
    # copies are unnecessary after hashing; preserve the exact raw ZIP bytes.
    for spec in catalog["artifacts"]:
        dest=out/spec["kind"]
        if dest.is_dir(): shutil.rmtree(dest)

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("out",type=Path);collect(ap.parse_args().out)
