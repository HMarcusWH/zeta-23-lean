"""Fresh staged compiler exports of independently defined goals.

The full V10 census is never rebuilt here; only the separately sealed MSM
definition/target closure is exported. Each independent preflight has its own
fresh stage. The stage is restored before a result is published.
"""
from __future__ import annotations
from contextlib import contextmanager
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from .policy import REPO,VERIFICATION,OPEN,PROFILE,read,modules,targets,type_targets,policy_digest,check_contract
from ..opica_round7_unified_compression.common import identity,load,loads,require,write,sha,digest,canonical,rows,safe_output,validate_edges
from ..opica_round7_unified_compression.compiler_export import run,bounded_log_lines,batch
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.transport import graph_fingerprint,verify,seal,reconstruct
from ..opica_round7_unified_compression.stage_overlay import verify as verify_stage
from ..opica_composition.inventory import expression_hash

TOOLS=("UnifiedExport","CandidateAudit","ComparatorTarget","MSMNamedAudit")
def source_files(scope):
    t=read("TARGETS.json")
    shared=t["canary_definitions"] if scope=="canary" else t["shared_definitions"]
    sources={m:VERIFICATION/(m+".lean") for m in shared}
    sources.update({m:REPO/r["path"] for m,r in modules(scope).items()})
    sources.update({m:(VERIFICATION if m=="MSMNamedAudit" else REPO/"verification/opica-round7")/(m+".lean") for m in TOOLS})
    return sources

def register(stage,overlay,module,path):
    require(module.replace("_","").isalnum() and module[0].isalpha(),"unsafe module name")
    dest=overlay/(module+".lean")
    require(not dest.exists() and path.is_file() and not path.is_symlink(),"staged module collision or missing source")
    dest.write_bytes(path.read_bytes())
    with (stage/"lakefile.toml").open("ab") as f:
        f.write(("\n[[lean_lib]]\nname = "+json.dumps(module)+"\nsrcDir = "+json.dumps(overlay.name)+"\n").encode())
    return dest

def cleanup_objects(stage,names):
    build=stage/".lake/build"
    if build.is_dir():
        for f in build.rglob("*"):
            if f.is_file() and f.name.split(".")[0] in names:f.unlink()

@contextmanager
def overlay(stage,scope,result):
    verify_stage(stage,result)
    path=stage/"r8_provider_overlay";path.mkdir(exist_ok=False)
    cfg=stage/"lakefile.toml";original=cfg.read_bytes();sources=source_files(scope)
    try:
        for module,source in sorted(sources.items()):register(stage,path,module,source)
        yield path
    finally:
        names={p.stem for p in path.glob("*.lean")}|set(sources)
        cfg.write_bytes(original);shutil.rmtree(path)
        cleanup_objects(stage,names)
        verify_stage(stage,result)

def epoch(stage,result,scope):
    r=load(result/"r7-stage.json");ident=identity()
    require({k:r[k] for k in ident}==ident,"MSM staged source differs")
    compiler=subprocess.check_output(["lake","env","lean","--version"],cwd=stage,text=True).strip()
    require("4.35.0" in compiler,"MSM compact compiler version differs")
    return {**ident,"compiler":compiler,"package_lock_sha256":sha(stage/"lake-manifest.json"),
            "stage_receipt_sha256":sha(result/"r7-stage.json"),"effective_source_digest":digest(r["files"]),
            "run":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
            "profile":PROFILE,"policy_sha256":policy_digest(),"msm_scope":scope,
            "definition_sha256":digest({m:sha(p) for m,p in source_files(scope).items()})}

def export(stage,scope,out,e):
    out.mkdir(exist_ok=False)
    ms=modules(scope);wanted=sorted(r["root"] for r in ms.values())
    sources=source_files(scope)
    # Build only registered goals/tools. Candidate proof source is not compiled here.
    require(run(stage,["lake","build",*sorted(sources)],out/"definition-build.log",15000)==0,"MSM definition compilation failed")
    names=sorted(set(sources)-set(TOOLS))
    driver=out/"MSMPropExport.lean"
    driver.write_text("import UnifiedExport\n"+"".join("import "+m+"\n" for m in sorted(ms))+
        "run_cmd OPICAUnifiedR7.exportPropositions #["+", ".join(json.dumps(x) for x in wanted)+"]\n",encoding="utf-8")
    require(run(stage,["lake","env","lean","-R",str(out),str(driver)],out/"proposition.log",1800)==0,"MSM proposition export failed")
    accepted=[];ends=[]
    with (out/"proposition.log").open("rb") as f:
        for line in bounded_log_lines(f):
            tag,_,body=line.partition(b"\t")
            if tag==b"R7_PROPOSITION":
                row=loads(body);row["type_sha256"]=expression_hash(row["type_expression"]);accepted.append(row)
            elif tag==b"R7_PROPOSITION_END":ends.append(loads(body))
    require(sorted(r["name"] for r in accepted)==wanted and ends==[wanted] and
        all(ms[r["module"]]["root"]==r["name"] for r in accepted),"MSM proposition denominator differs")
    with (out/"propositions.jsonl").open("xb") as f:
        for row in sorted(accepted,key=lambda r:r["name"]):f.write(canonical(row))
    driver=out/"MSMClosureExport.lean"
    driver.write_text("import UnifiedExport\n"+"".join("import "+m+"\n" for m in names)+
        "set_option maxHeartbeats 0\nset_option maxRecDepth 4096\nrun_cmd OPICAUnifiedR7.exportModuleClosure #["+
        ", ".join(json.dumps(m) for m in names)+"]\n",encoding="utf-8")
    require(run(stage,["lake","env","lean","-R",str(out),str(driver)],out/"closure.log",3600)==0,"MSM definition closure export failed")
    seen=set();marker=None;local_count=0
    with (out/"edges.jsonl").open("xb") as dst,(out/"closure.log").open("rb") as log:
        for line in bounded_log_lines(log):
            tag,_,body=line.partition(b"\t")
            if tag==b"R7_CLOSURE_END":
                require(marker is None,"duplicate MSM closure marker");marker=loads(body)
            elif tag==b"R7_EDGE":
                r=validate_edges(loads(body));require(r["name"] not in seen and r["value_complete"],"incomplete or duplicate MSM closure")
                seen.add(r["name"]);local_count+=int(r["module"] in names);dst.write(canonical(r))
    require(marker and marker["count"]==len(seen) and marker["local_count"]==local_count and set(marker["modules"])==set(names),
            "MSM closure denominator differs")
    existing=type_targets(scope)
    native=None
    native_types={}
    if existing:
        requested=[(t["root"],t["module"]) for t in existing]
        native=batch(stage,out/"native-targets",sorted({m for _,m in requested}),requested,support_names=[])
        require(native["status"]=="COMPLETE","MSM historical theorem export incomplete")
        native_types={r["name"]:r["type_sha256"] for r in rows(out/"native-targets/types.jsonl")}
        require(set(native_types)=={t["root"] for t in existing},"historical theorem type denominator differs")
    g=Graph(out/"extension.sqlite")
    try:
        g.add_edges(out/"edges.jsonl");g.add_propositions(out/"propositions.jsonl",module_policy=ms)
        if existing:
            g.add_edges(out/"native-targets/edges.jsonl")
            g.add_types(out/"native-targets/types.jsonl")
            g.add_failures(out/"native-targets/type-failures.jsonl")
        require(not g.missing() and g.coverage()["uninspectable_values"]==0,"incomplete definition dependency closure")
        fp=graph_fingerprint(g)
    finally:g.db.close()
    r={"schema":"OPICA_MSM_DEFINITION_EXPORT_V1","epoch":e,"scope":scope,"goals":sorted(wanted+list(native_types)),
       "types":{**{r["name"]:r["type_sha256"] for r in accepted},**native_types},"native_theorems":native,"closure":len(seen),"graph_sha256":fp,
       "sources":{n:sha(p) for n,p in sources.items()},
       "products":{n:sha(out/n) for n in ("edges.jsonl","propositions.jsonl","extension.sqlite")},
       "status":"PASS_EXACT_DEFINITION_EXPORT","claims":OPEN}
    write(out/"DEFINITION_EXPORT.json",r);seal(out)
    return r

def preflight(stage,result,out,scope="research"):
    check_contract();out=safe_output(out);e=epoch(stage,result,scope)
    with overlay(stage,scope,result):
        r=export(stage,scope,out/"definitions",e)
    write(out/"MSM_TARGET_PREFLIGHT.json",{"epoch":e,"definition_export":r,"status":"PASS_TARGET_SOURCE_ONLY","claims":OPEN})
    seal(out)

def verify_export(path,scope="research"):
    verify(path)
    r=load(path/"DEFINITION_EXPORT.json")
    require(r["schema"]=="OPICA_MSM_DEFINITION_EXPORT_V1" and r["scope"]==scope and r["status"]=="PASS_EXACT_DEFINITION_EXPORT",
            "wrong MSM definition export")
    require(r["epoch"]["policy_sha256"]==policy_digest() and {k:r["epoch"][k] for k in identity()}==identity(),
            "MSM definition source differs")
    require(r["sources"]=={n:sha(p) for n,p in source_files(scope).items()},"MSM definition source hashes differ")
    require(r["products"]=={n:sha(path/n) for n in ("edges.jsonl","propositions.jsonl","extension.sqlite")},
            "MSM definition artifact differs")
    expected={x["name"]:expression_hash(x["type_expression"]) for x in rows(path/"propositions.jsonl")}
    existing=type_targets(scope)
    if existing:
        native=r["native_theorems"];d=path/"native-targets"
        require(native["status"]=="COMPLETE" and native["type_failures"]==0 and native["uninspectable_values"]==0,"historical theorem export incomplete")
        raw=list(rows(d/"types.jsonl"))
        require({(x["name"],x["module"]) for x in raw}=={(t["root"],t["module"]) for t in existing},"historical theorem export identities differ")
        require(not set(expected)&{x["name"] for x in raw},"duplicate theorem and proposition identity")
        require(all(expression_hash(x["type_expression"])==x["type_sha256"] for x in raw),"historical theorem type digest differs")
        expected.update({x["name"]:x["type_sha256"] for x in raw})
    else:require(r["native_theorems"] is None,"unexpected historical theorem export")
    require(r["goals"]==sorted(x["root"] for x in targets(scope)) and
            r["types"]==expected,
            "MSM exact proposition inventory differs")
    g=Graph(path/"extension.sqlite",existing=True)
    try:
        require(graph_fingerprint(g)==r["graph_sha256"],"MSM definition graph differs")
        for t in targets(scope):
            statement=g.target_statement(t["root"],t["kind"])
            require(statement and statement["type_sha256"]==expected[t["root"]],"historical definition/type graph binding differs")
    finally:g.db.close()
    return r

def augment(base,preflights,out):
    """Independently reconstruct V10 shards twice, then join independent MSM exports."""
    out=safe_output(out);verify(base);base_epoch=load(base/"EPOCH_MANIFEST.json")
    require(load(base/"SOURCE_COVERAGE.json")["complete_graph"] is True,"V10 full graph incomplete")
    require(len(preflights)==2,"two MSM compiler preflight partitions required")
    pp=[]
    for f in preflights:
        verify(f);r=verify_export(f/"definitions")
        outer=load(f/"MSM_TARGET_PREFLIGHT.json")
        require(outer["definition_export"]==r and outer["epoch"]==r["epoch"],"MSM preflight wrapper differs")
        for k in ("head","tree","compiler","package_lock_sha256","effective_source_digest","run","attempt"):
            require(r["epoch"][k]==base_epoch[k],"MSM/V10 epoch mismatch: "+k)
        pp.append((f/"definitions",r))
    require(pp[0][1]["graph_sha256"]==pp[1][1]["graph_sha256"] and pp[0][1]["types"]==pp[1][1]["types"],
            "independent MSM definition exports differ")
    fingerprints=[]
    for i,(folder,r) in enumerate(pp):
        dest=out/("graph.sqlite" if i==0 else "independent.sqlite")
        reconstruct(base,dest);g=Graph(dest,existing=True)
        try:
            g.add_edges(folder/"edges.jsonl");g.add_propositions(folder/"propositions.jsonl",module_policy=modules())
            for t in type_targets():
                original=g.target_statement(t["root"],"type")
                require(original and original["type_sha256"]==r["types"][t["root"]],"historical theorem differs from full independent atlas")
            if type_targets():
                g.add_edges(folder/"native-targets/edges.jsonl")
                g.add_types(folder/"native-targets/types.jsonl")
                g.add_failures(folder/"native-targets/type-failures.jsonl")
            require(not g.missing() and g.coverage()["uninspectable_values"]==0,"augmented graph incomplete")
            fingerprints.append(graph_fingerprint(g))
        finally:g.db.close()
    require(fingerprints[0]==fingerprints[1],"independent augmented graph differs")
    e={**base_epoch,"profile":PROFILE,"policy_sha256":policy_digest(),"msm_scope":"research",
       "definition_sha256":pp[0][1]["epoch"]["definition_sha256"]}
    write(out/"EPOCH_MANIFEST.json",e)
    write(out/"MSM_GRAPH_RECEIPT.json",{"schema":"OPICA_MSM_GRAPH_JOIN_V1","epoch":e,"graph_sha256":fingerprints[0],
       "base_manifest_sha256":sha(base/"TRANSPORT_MANIFEST.json"),"base_fingerprint":load(base/"GRAPH_FINGERPRINT.json")["sha256"],
       "definition_exports":[sha(f/"DEFINITION_EXPORT.json") for f,_ in pp],"types":pp[0][1]["types"],
       "status":"PASS_INDEPENDENT_JOIN","claims":OPEN})
    # Both files are equal by canonical graph identity, not SQLite page layout.
    (out/"independent.sqlite").unlink()
    seal(out)

def check_graph(path):
    verify(path);r=load(path/"MSM_GRAPH_RECEIPT.json");e=load(path/"EPOCH_MANIFEST.json")
    require(r["epoch"]==e and e["policy_sha256"]==policy_digest() and {k:e[k] for k in identity()}==identity(),
            "MSM graph source differs")
    g=Graph(path/"graph.sqlite",existing=True)
    try:require(graph_fingerprint(g)==r["graph_sha256"],"MSM graph fingerprint differs")
    finally:g.db.close()
    return e

if __name__=="__main__":
    a=argparse.ArgumentParser();sub=a.add_subparsers(dest="mode",required=True)
    p=sub.add_parser("preflight")
    for n in ("stage","result","out"):p.add_argument(n,type=Path)
    p.add_argument("--scope",choices=["research","canary"],default="research")
    j=sub.add_parser("augment");j.add_argument("base",type=Path);j.add_argument("preflights",type=Path);j.add_argument("out",type=Path)
    x=a.parse_args()
    if x.mode=="preflight":preflight(x.stage,x.result,x.out,x.scope)
    else:augment(x.base,sorted(p for p in x.preflights.iterdir() if (p/"MSM_TARGET_PREFLIGHT.json").is_file()),x.out)
