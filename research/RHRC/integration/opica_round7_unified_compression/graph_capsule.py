"""Exact target graph projections of the independently reconstructed global atlas.

A capsule is NOT a new discovery population. Global FFBBP/OoL results and
the frozen candidate menu remain authoritative. The projection digest binds
every retained graph row and all three edge channels to the global producer.
Any compiler-introduced dependency outside the slice is a coverage stop.
"""
from __future__ import annotations
import argparse
import hashlib
import os
from pathlib import Path
import sqlite3
from .common import HERE,canonical,digest,identity,load,loads,require,safe_output,sha,write
from .dependency_graph import Graph
from .transport import graph_fingerprint,verify,seal
from ..opica_composition.contracts import TargetSpec

def support(graph,plan):
    if "frozen" not in plan:return set(),set(),set(),set()
    f=plan["frozen"];t=TargetSpec.from_dict(f["target"])
    statement=graph.target_statement(t.declaration,t.target_kind)
    require(statement is not None and statement["type_sha256"]==t.expected_type_hash,
            "capsule exact target absent")
    require(digest(statement)==f["statement_digest"],"capsule target statement differs")
    donors=set(t.allowed_constants.values())
    typed=set(donors);props=set()
    seeds=set(donors)
    if t.target_kind=="type":
        typed.add(t.declaration);seeds.add(t.declaration)
    else:
        props.add(t.declaration);seeds.update(statement["type_constants"])
    require(all(graph.statement(n) is not None for n in typed),"capsule atlas missing")
    members=graph.closure_many(seeds)
    require(graph.check_closed(members),"capsule closure boundary incomplete")
    return seeds,members,typed,props

def selections(graph,members,typed,props):
    for table,values in (("cap_member",members),("cap_type",typed),("cap_prop",props)):
        graph.db.execute("DROP TABLE IF EXISTS "+table)
        graph.db.execute("CREATE TEMP TABLE "+table+"(name TEXT PRIMARY KEY)")
        graph.db.executemany("INSERT INTO "+table+" VALUES(?)",((v,) for v in sorted(values)))
    return (
        ("node","SELECT n.raw FROM node n JOIN cap_member c ON n.name=c.name ORDER BY n.name"),
        ("atlas","SELECT a.raw FROM atlas a JOIN cap_type c ON a.name=c.name ORDER BY a.name"),
        ("proposition","SELECT p.raw FROM proposition p JOIN cap_prop c ON p.name=c.name ORDER BY p.name"),
        ("edge","SELECT e.src,e.dst,e.channel,e.multiplicity FROM edge e JOIN cap_member c ON e.src=c.name ORDER BY e.src,e.dst,e.channel"),
        ("failure","SELECT f.name,f.module,f.reason FROM type_failure f JOIN cap_type c ON f.name=c.name ORDER BY f.name"))

def projected_fingerprint(graph,sets):
    h=hashlib.sha256()
    for table,query in selections(graph,*sets[1:]):
        h.update((table+"\0").encode())
        for row in graph.db.execute(query):
            raw=row[0] if len(row)==1 and isinstance(row[0],bytes) else canonical(list(row))
            h.update(str(len(raw)).encode()+b":"+raw)
    return h.hexdigest()

def record(graph,plan):
    sets=support(graph,plan)
    seeds,members,typed,props=sets
    return {"target":plan["id"],"plan_sha256":digest(plan),"freeze_sha256":plan.get("freeze_sha256"),
            "seeds_sha256":digest(sorted(seeds)),"membership_sha256":digest(sorted(members)),
            "members":len(members),"atlas":len(typed),"propositions":len(props),
            "projection_sha256":projected_fingerprint(graph,sets),
            "status":"COMPLETE_EXECUTION_CAPSULE" if "frozen" in plan else "BLOCKED_TARGET_EXPORT"}

def authority(products,independent,out):
    """Independent DB produced by transport.reconstruct, never an unverified cache."""
    verify(products);epoch=load(products/"EPOCH_MANIFEST.json")
    require({k:epoch[k] for k in identity()}==identity(),"global capsule source differs")
    expected=load(products/"GRAPH_FINGERPRINT.json")
    require(expected["epoch"]==epoch,"global graph epoch differs")
    g=Graph(independent,existing=True);records=[]
    try:
        require(graph_fingerprint(g)==expected["sha256"],"independent global graph differs")
        from .scope_contract import audit
        scope_audit=audit(g,epoch,load(products/"SOURCE_COVERAGE.json")["scope"])
        require(scope_audit==load(products/"MANDATORY_SCOPE_AUDIT.json"),"independent mandatory closure scope differs")
        from .target_freeze import base_targets,freeze
        from .campaign import discover
        from .common import rows
        policies={p["id"]:p for p in base_targets()}
        original=load(products/"CAMPAIGN_RESULTS.json")
        selected={p["id"] for p in original}
        require(len(selected)==len(original) and selected<=policies.keys(),"discovery target denominator differs")
        contacts,frontier,replayed=discover(g,epoch,selected)
        require({p["id"] for p in replayed}==selected and len(replayed)==len(original),"independent retrieval denominator differs")
        compared={p["id"]:p for p in replayed};interrupted={}
        for p in original:
            q=compared[p["id"]]
            if p==q and not p.get("provenance",{}).get("operational_stop"):continue
            if p.get("provenance",{}).get("operational_stop") or q.get("provenance",{}).get("operational_stop"):
                require(p.get("frozen")==q.get("frozen"),"operationally interrupted target freeze differs")
                # A prefix can be retained as evidence, never as complete independent discovery.
                a=[r["action_id"] for r in p.get("candidates",[])]
                b=[r["action_id"] for r in q.get("candidates",[])]
                common=min(len(a),len(b))
                require(a[:common]==b[:common],"operational interruption changed deterministic search prefix")
                interrupted[p["id"]]={"producer_candidates":len(a),"replay_candidates":len(b),"common_prefix":common}
            else:require(p==q,"independent complete retrieval differs: "+p["id"])
        require(contacts==list(rows(products/"FFBBP_CONTACTS.jsonl")),"independent FFBBP contact replay differs")
        require(frontier==load(products/"OOL_DISCOVERY_FRONTIER.json"),"independent OoL frontier replay differs")
        for plan in original:
            if plan["id"] in interrupted:
                records.append({"target":plan["id"],"plan_sha256":digest(plan),"status":"BLOCKED_CAPSULE_COVERAGE",
                                "reason":"OPERATIONAL_INTERRUPTION_REQUIRES_FRESH_REPLAY"})
                continue
            try:
                if "frozen" in plan:
                    f,*_=freeze(g,epoch,policies[plan["id"]])
                    require(f==plan["frozen"] and digest(f)==plan["freeze_sha256"],"independent global freeze differs")
                records.append(record(g,plan))
            except (ValueError,KeyError,TypeError,sqlite3.Error) as exc:
                records.append({"target":plan["id"],"plan_sha256":digest(plan),
                    "status":"BLOCKED_CAPSULE_COVERAGE","reason":str(exc)[:1000]})
        population=g.coverage()
    finally:g.db.close()
    require(len({r["target"] for r in records})==len(records),"duplicate capsule target")
    write(out,{"schema":"OPICA_R8_GLOBAL_FREEZE_V1","epoch":epoch,"graph_sha256":expected["sha256"],
        "products_manifest_sha256":sha(products/"TRANSPORT_MANIFEST.json"),"targets":records,
        "population":population,"mandatory_scope_sha256":sha(products/"MANDATORY_SCOPE_AUDIT.json"),
        "mandatory_scope_status":scope_audit["status"],"operational_interruptions":interrupted,
        "independent_discovery":{"status":"PARTIAL_OPERATIONAL_INTERRUPTION" if interrupted else "PASS_EXACT_RECONSTRUCTED_DISCOVERY",
            "targets":len(original),"plans_sha256":digest(original),"contacts_sha256":sha(products/"FFBBP_CONTACTS.jsonl"),
            "frontier_sha256":sha(products/"OOL_DISCOVERY_FRONTIER.json")},
        "authority":"GLOBAL_FREEZE_NOT_PROOF"})

def make_projection(source,dest,sets):
    # Read only the verified original rows. A new SQLite file receives the
    # exact projection; no copying of extraneous atlas or graph pages.
    source.db.commit()
    selections(source,*sets[1:])
    g=Graph(dest)
    try:
        queries={
          "node":"SELECT n.* FROM node n JOIN cap_member c ON n.name=c.name ORDER BY n.name",
          "atlas":"SELECT a.* FROM atlas a JOIN cap_type c ON a.name=c.name ORDER BY a.name",
          "proposition":"SELECT p.* FROM proposition p JOIN cap_prop c ON p.name=c.name ORDER BY p.name",
          "edge":"SELECT e.* FROM edge e JOIN cap_member c ON e.src=c.name ORDER BY e.src,e.dst,e.channel",
          "type_failure":"SELECT f.* FROM type_failure f JOIN cap_type c ON f.name=c.name ORDER BY f.name"}
        with g.db:
            for table,query in queries.items():
                n={"node":6,"atlas":4,"proposition":4,"edge":4,"type_failure":3}[table]
                g.db.executemany("INSERT INTO "+table+" VALUES("+",".join("?" for _ in range(n))+")",source.db.execute(query))
        return graph_fingerprint(g)
    finally:g.db.close()

def build(products,authority_path,out,group,groups=6):
    verify(products);a=load(authority_path);epoch=load(products/"EPOCH_MANIFEST.json")
    require(a["schema"]=="OPICA_R8_GLOBAL_FREEZE_V1" and a["epoch"]==epoch
            and a["products_manifest_sha256"]==sha(products/"TRANSPORT_MANIFEST.json")
            and a["graph_sha256"]==load(products/"GRAPH_FINGERPRINT.json")["sha256"],"global authority binding differs")
    plans={p["id"]:p for p in load(products/"CAMPAIGN_RESULTS.json")}
    by={r["target"]:r for r in a["targets"]}
    require(set(plans)==set(by) and 0<=group<groups,"capsule group denominator differs")
    out=safe_output(out);g=Graph(products/"graph.sqlite",existing=True)
    names=sorted(plans)[group::groups]
    require(len(names)<=6,"capsule group exceeds fixed artifact slots")
    try:
        require(graph_fingerprint(g)==a["graph_sha256"],"global SQLite fingerprint differs")
        for i,name in enumerate(names):
            plan=plans[name];r=by[name];dest=out/name;dest.mkdir()
            require(r["plan_sha256"]==digest(plan),"global plan differs")
            write(dest/"EPOCH_MANIFEST.json",epoch);write(dest/"CAMPAIGN_RESULTS.json",[plan])
            if r["status"]=="BLOCKED_CAPSULE_COVERAGE":
                # A blocked capsule is diagnostic; never execute an incomplete graph.
                write(dest/"CAPSULE.json",{"record":r,"global_authority_sha256":sha(authority_path),"epoch":epoch})
            else:
                sets=support(g,plan);require(record(g,plan)==r,"projection differs from global authority")
                fingerprint=make_projection(g,dest/"graph.sqlite",sets)
                require(fingerprint==r["projection_sha256"],"serialized projection differs")
                write(dest/"CAPSULE.json",{"record":r,"global_authority_sha256":sha(authority_path),"epoch":epoch,
                    "bytes":(dest/"graph.sqlite").stat().st_size,"global_bytes":(products/"graph.sqlite").stat().st_size})
            seal(dest)
            if "GITHUB_OUTPUT" in os.environ:
                with open(os.environ["GITHUB_OUTPUT"],"a",encoding="utf-8") as stream:stream.write(f"target{i}={name}\n")
        write(out/"GROUP.json",{"group":group,"targets":names,"global_authority_sha256":sha(authority_path),"epoch":epoch})
    finally:g.db.close()

def verify_capsule(path,authority_path,lane,*,check_runtime=True):
    verify(path);a=load(authority_path);c=load(path/"CAPSULE.json");epoch=load(path/"EPOCH_MANIFEST.json")
    require(c["global_authority_sha256"]==sha(authority_path) and c["epoch"]==a["epoch"]==epoch,"capsule authority or epoch differs")
    require({k:epoch[k] for k in identity()}==identity(),"capsule source differs")
    if check_runtime:
        require(epoch["run"]==os.environ.get("GITHUB_RUN_ID") and epoch["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT"),"capsule run attempt differs")
    matched=[r for r in a["targets"] if r["target"]==lane]
    require(len(matched)==1 and matched[0]==c["record"],"capsule outside global authority")
    plans=load(path/"CAMPAIGN_RESULTS.json")
    require(len(plans)==1 and plans[0]["id"]==lane and digest(plans[0])==matched[0]["plan_sha256"],"capsule plan differs")
    require(matched[0]["status"]!="BLOCKED_CAPSULE_COVERAGE","capsule coverage blocked; inspect global receipt")
    g=Graph(path/"graph.sqlite",existing=True)
    try:
        require(record(g,plans[0])==matched[0] and graph_fingerprint(g)==matched[0]["projection_sha256"],"capsule graph rows differ")
        require(g.coverage()["declarations"]==matched[0]["members"],"extraneous capsule declarations")
    finally:g.db.close()
    return plans[0]

def frozen_inputs(graph,plan,epoch,policy):
    """Use the global freeze, never rerank on a projected atlas."""
    from types import SimpleNamespace
    from ..opica_composition.contracts import GrammarProfile,SearchBudget
    from ..opica_composition.inventory import expression_hash
    f=plan["frozen"];t=TargetSpec.from_dict(f["target"])
    require(f["epoch"]==epoch and f["target_policy"]==policy and digest(f)==plan["freeze_sha256"],"capsule frozen policy differs")
    require(expression_hash(f["expected_expression"])==t.expected_type_hash,"capsule exact expression differs")
    require({r["id"]:r["declaration"] for r in f["constant_table"]}==t.allowed_constants,"capsule donor table differs")
    statements=[]
    for r in f["constant_table"]:
        row=graph.statement(r["declaration"])
        require(row is not None and row["module"]==r["module"],"capsule donor origin differs")
        statements.append({"declaration":r["declaration"],"module":r["module"],
                           "type_expression":row["type_expression"],"type_sha256":row["type_sha256"]})
    return f,SimpleNamespace(statements=statements),GrammarProfile(sorted(t.forbidden_constants),[]),SearchBudget.from_dict(f["budget"])

if __name__=="__main__":
    ap=argparse.ArgumentParser();sub=ap.add_subparsers(dest="mode",required=True)
    a=sub.add_parser("authority")
    for name in ("products","independent","out"):a.add_argument(name,type=Path)
    b=sub.add_parser("build")
    for name in ("products","authority_path","out"):b.add_argument(name,type=Path)
    b.add_argument("group",type=int);b.add_argument("--groups",type=int,default=6)
    c=sub.add_parser("verify")
    for name in ("path","authority_path"):c.add_argument(name,type=Path)
    c.add_argument("lane")
    x=ap.parse_args()
    if x.mode=="authority":authority(x.products,x.independent,x.out)
    elif x.mode=="build":build(x.products,x.authority_path,x.out,x.group,x.groups)
    else:verify_capsule(x.path,x.authority_path,x.lane)
