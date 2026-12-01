"""Canonical lossless data products and bounded transport manifests."""
from __future__ import annotations
from pathlib import Path
import argparse
from .common import canonical,load,require,sha,write,rows,MAX_ROW

LIMIT=40*1024*1024
def shard_rows(output, prefix, values):
    output.mkdir(parents=True,exist_ok=True);result=[];stream=None;path=None;size=count=0
    try:
        for row in values:
            raw=canonical(row)
            require(len(raw)<=MAX_ROW,"oversize transport row")
            if stream is None or size+len(raw)>LIMIT:
                if stream is not None:
                    stream.close();result.append({"path":path.name,"bytes":size,"count":count,"sha256":sha(path)})
                path=output/f"{prefix}-{len(result):05d}.jsonl";stream=path.open("xb");size=count=0
            stream.write(raw);size+=len(raw);count+=1
    finally:
        if stream is not None:
            stream.close();result.append({"path":path.name,"bytes":size,"count":count,"sha256":sha(path)})
    return result

def graph_fingerprint(graph):
    import hashlib
    h=hashlib.sha256()
    for table,query in (
        ("node","SELECT raw FROM node ORDER BY name"),
        ("atlas","SELECT raw FROM atlas ORDER BY name"),
        ("proposition","SELECT raw FROM proposition ORDER BY name"),
        ("edge","SELECT src,dst,channel,multiplicity FROM edge ORDER BY src,dst,channel"),
        ("failure","SELECT name,module,reason FROM type_failure ORDER BY name")):
        h.update((table+"\0").encode())
        for row in graph.db.execute(query):
            raw=row[0] if len(row)==1 and isinstance(row[0],bytes) else canonical(list(row))
            h.update(str(len(raw)).encode()+b":"+raw)
    return h.hexdigest()

def export_graph(graph,out,epoch):
    from .common import loads
    data=out/"canonical";data.mkdir()
    write(out/"GRAPH_FINGERPRINT.json",{"schema":"OPICA_R7_GRAPH_FINGERPRINT_V1","epoch":epoch,"sha256":graph_fingerprint(graph)})
    dep=shard_rows(data,"dependency",(loads(r[0]) for r in graph.db.execute("SELECT raw FROM node ORDER BY name")))
    atlas=shard_rows(data,"atlas",(loads(r[0]) for r in graph.db.execute("SELECT raw FROM atlas ORDER BY name")))
    failures=shard_rows(data,"type-failure",({"name":n,"module":m,"reason":r} for n,m,r in graph.db.execute("SELECT name,module,reason FROM type_failure ORDER BY name")))
    propositions=shard_rows(data,"proposition",(loads(r[0]) for r in graph.db.execute("SELECT raw FROM proposition ORDER BY name")))
    write(out/"PROPOSITION_INDEX.json",{"schema":"OPICA_R7_PROPOSITION_INDEX_V1","epoch":epoch,"rows":sum(x["count"] for x in propositions),"shards":propositions})
    write(out/"DEPENDENCY_INDEX.json",{"schema":"OPICA_R7_DEPENDENCY_INDEX_V1","epoch":epoch,
          "rows":sum(x["count"] for x in dep),"shards":dep})
    write(out/"TYPE_ATLAS_INDEX.json",{"schema":"OPICA_R7_TYPE_ATLAS_INDEX_V1","epoch":epoch,
          "rows":sum(x["count"] for x in atlas),"shards":atlas,"failures":failures})

def manifest(directory):
    directory=Path(directory);result={}
    for p in sorted(directory.rglob("*")):
        require(not p.is_symlink(),"linked evidence refused")
        if p.is_file() and p != directory/"TRANSPORT_MANIFEST.json":
            name=p.relative_to(directory).as_posix()
            result[name]={"bytes":p.stat().st_size,"sha256":sha(p)}
    return result

def seal(directory):
    write(directory/"TRANSPORT_MANIFEST.json",{"schema":"OPICA_R7_TRANSPORT_V1","files":manifest(directory)})

def verify(directory):
    data=load(directory/"TRANSPORT_MANIFEST.json")
    require(data["schema"]=="OPICA_R7_TRANSPORT_V1" and data["files"]==manifest(directory),"transport mismatch")
    return data

FIRST_GENERATION = "FIRST_GENERATION_MANIFEST.json"
_RECURSION_PATHS = {"generations", "RECURSION_BLOCKER.json", FIRST_GENERATION, "TRANSPORT_MANIFEST.json"}

def first_generation_manifest(directory):
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(), "invalid qualification evidence directory")
    result = {}
    for entry in sorted(directory.iterdir()):
        if entry.name in _RECURSION_PATHS:
            continue
        require(not entry.is_symlink(), "linked qualification evidence refused")
        paths = entry.rglob("*") if entry.is_dir() else (entry,)
        for path in sorted(paths):
            require(not path.is_symlink(), "linked qualification evidence refused")
            if path.is_file():
                result[path.relative_to(directory).as_posix()] = {"bytes": path.stat().st_size, "sha256": sha(path)}
    require("ALTERNATE_RESULTS.json" in result, "qualification results absent")
    return result

def seal_first_generation(directory):
    directory = Path(directory)
    write(directory / FIRST_GENERATION, {"schema": "OPICA_R9_FIRST_GENERATION_V1",
                                         "files": first_generation_manifest(directory)})

def verify_first_generation(directory):
    directory = Path(directory)
    path = directory / FIRST_GENERATION
    require(not path.is_symlink(), "linked first generation seal")
    data = load(path)
    require(data == {"schema": "OPICA_R9_FIRST_GENERATION_V1",
                     "files": first_generation_manifest(directory)}, "first-generation transport mismatch")
    return data

def recursive_parent(directory):
    directory = Path(directory)
    verify_first_generation(directory)
    root = load(directory / "ALTERNATE_RESULTS.json")
    return {"schema": "OPICA_R9_RECURSIVE_PARENT_V1", "epoch": root["epoch"],
            "group": root.get("group"), "first_generation_sha256": sha(directory / FIRST_GENERATION)}

def bind_recursive(directory):
    directory = Path(directory)
    sub = directory / "generations"
    require(sub.is_dir() and not sub.is_symlink(), "invalid recursive evidence directory")
    verify(sub)
    write(sub / "RECURSIVE_PARENT.json", recursive_parent(directory))
    (sub / "TRANSPORT_MANIFEST.json").unlink()
    seal(sub)

def verify_recursive(directory):
    directory = Path(directory)
    sub = directory / "generations"
    require(sub.is_dir() and not sub.is_symlink(), "invalid recursive evidence directory")
    verify(sub)
    require(load(sub / "RECURSIVE_PARENT.json") == recursive_parent(directory),
            "recursive parent identity differs")
    return load(sub / "RECURSIVE_GENERATIONS.json")

def reconstruct(directory,output):
    from .dependency_graph import Graph
    graph=Graph(output)
    dep=load(directory/"DEPENDENCY_INDEX.json");typ=load(directory/"TYPE_ATLAS_INDEX.json")
    prop=load(directory/"PROPOSITION_INDEX.json")
    require(dep["epoch"]==typ["epoch"]==prop["epoch"],"mixed graph and atlas epoch")
    try:
        for idx,adder in [(dep["shards"],graph.add_edges),(typ["shards"],graph.add_types),(typ["failures"],graph.add_failures),(prop["shards"],graph.add_propositions)]:
            for r in idx:
                p=directory/"canonical"/r["path"]
                require(p.parent==directory/"canonical" and p.stat().st_size==r["bytes"] and sha(p)==r["sha256"],"shard hash mismatch")
                require(sum(1 for _ in rows(p))==r["count"],"shard count differs")
                adder(p)
        coverage=graph.coverage()
        require(coverage["declarations"]==dep["rows"] and coverage["atlas"]==typ["rows"] and coverage["independent_propositions"]==prop["rows"],"independent census mismatch")
        expected=load(directory/"GRAPH_FINGERPRINT.json")
        require(expected["epoch"]==dep["epoch"] and expected["sha256"]==graph_fingerprint(graph),"independent complete graph fingerprint differs")
        return coverage
    finally:graph.db.close()

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("mode",choices=["seal","verify","reconstruct"]);p.add_argument("directory",type=Path);p.add_argument("--output",type=Path);a=p.parse_args()
    if a.mode=="seal":seal(a.directory)
    elif a.mode=="verify":verify(a.directory)
    else:
        require(a.output is not None,"independent database path required")
        print(reconstruct(a.directory,a.output))
