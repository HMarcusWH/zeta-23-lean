"""Generate exact closure measurements and bounded discovery menus.

Does not execute unreviewed target types as proofs. The existing OPICA
governed executor is invoked only by a later source/worker-qualified successor.
"""
from __future__ import annotations
import argparse
import os
from collections import Counter
from pathlib import Path
from types import SimpleNamespace
from .common import HERE, AXIOMS, digest, local, load, rows, require, safe_output, sha, write, canonical, identity
from .dependency_graph import Graph

TERMINALS=("P1","P2","P3","D3","F2","F3")

def load_lanes(inputs, graph):
    lanes={};epoch=None;inventory=None
    canary=os.environ.get("R7_CANARY")=="1"
    fixture=load(HERE/"CANARY_TARGETS.json") if canary else None
    allowed=set(fixture["compiler_partitions"])|{"propositions"} if canary else {"roots","frontier","propositions","0","1","2","3"}
    for directory in sorted(inputs.iterdir()):
        if not (directory/"lane.json").is_file():continue
        lane=load(directory/"lane.json")
        require(lane["schema"]=="OPICA_R7_COMPILER_LANE_V1" and lane["proof_acceptance"] is False,"unexpected compiler lane")
        name=lane["lane"];require(name in allowed and lane["groups"]==4 and name not in lanes,"invalid or duplicate compiler lane")
        e=load(directory/"epoch.json");require(e==lane["epoch"],"lane epoch mismatch")
        require((e.get("scope")=="PRODUCTION_CANARY_ONLY")==canary,"canary compiler lane leaked across scopes")
        require(all(e[k]==v for k,v in identity().items()),"lane source differs from checked-out source")
        require(e["run"]==os.environ.get("GITHUB_RUN_ID") and e["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT"),"mixed run/attempt")
        inv=load(directory/"source-coverage.json")
        if epoch is None:epoch,inventory=e,inv
        require(epoch==e and inventory==inv,"mixed compiler epochs or effective source")
        modules=[]
        for batch in lane["batches"]:
            modules.extend(batch["modules"])
            if batch["status"] not in {"COMPLETE","PARTIAL_TYPE_FAILURES"}:continue
            label=batch["batch"];require(label=="roots" or label.startswith("batch-") and label[6:].isdigit(),"invalid batch path")
            base=directory/label
            if batch.get("producer_epoch") and batch["producer_epoch"]!=e:
                from .checkpoint_transport import stable_epoch
                lineage=load(directory/"CHECKPOINT_LINEAGE.json")
                require(stable_epoch(batch["producer_epoch"])==stable_epoch(e) and
                    int(batch["producer_epoch"]["attempt"])<int(e["attempt"]) and
                    lineage["consumer_attempt"]==e["attempt"] and lineage["run"]==e["run"],
                    "cross-attempt compiler lineage differs")
            from .transport import verify
            verify(base)
            require(sha(base/"TRANSPORT_MANIFEST.json")==batch["transport_sha256"],"compiler batch manifest differs")
            require(set(batch["products"])=={"edges.jsonl","types.jsonl","type-failures.jsonl"},"unexpected compiler product set")
            for path,h in batch["products"].items():
                require(sha(base/path)==h,"compiler product hash mismatch")
            graph.add_edges(base/"edges.jsonl");graph.add_types(base/"types.jsonl");graph.add_failures(base/"type-failures.jsonl")
        if name not in {"roots","frontier","propositions"} and not canary:
            closure=lane.get("closure")
            if closure and closure["status"] in {"COMPLETE","PARTIAL_VALUES"}:
                require(set(closure["products"])=={"edges.jsonl"} and sha(directory/"closure/edges.jsonl")==closure["products"]["edges.jsonl"],"closure product mismatch")
                graph.add_edges(directory/"closure/edges.jsonl")
            wanted=[m for i,m in enumerate(sorted(inv)) if i%lane["groups"]==int(name)]
            require(len(modules)==len(set(modules)) and set(modules)==set(wanted),"module partition incomplete")
        if name in {"roots","frontier"} or canary and name in fixture["compiler_partitions"]:
            from .compiler_export import root_requests
            requested=[tuple(x) for x in fixture["compiler_partitions"][name]] if canary else root_requests(name)
            seen=[tuple(x) for b in lane["batches"] for x in b.get("requested_roots",[])]
            require(len(seen)==len(set(seen)) and set(seen)==set(requested),"root lane exact request inventory differs")
        if name=="propositions":
            require(not lane["batches"] and lane["closure"] is None,"unexpected proposition lane graph products")
            prop=lane.get("propositions")
            if prop and prop["status"] in {"COMPLETE","PARTIAL_PROPOSITION_EXPORT"}:
                path=directory/"propositions/propositions.jsonl"
                from .target_freeze import base_targets
                wanted=sorted(r["root"] for r in base_targets() if r.get("kind")=="value")
                require(prop["wanted"]==wanted and sha(path)==prop["sha256"],"proposition inventory/product hash differs")
                require(sorted(r["name"] for r in rows(path))==prop["received"],"proposition received denominator differs")
                graph.add_propositions(path)
        lanes[name]=lane
    require(epoch is not None and inventory is not None,"no authenticated compiler lane")
    return epoch,inventory,lanes

def origin_counts(graph, names):
    # The closure set is materialized as a temporary table, not SQL interpolation.
    db=graph.db
    with db:
        db.execute("DROP TABLE IF EXISTS measure")
        db.execute("CREATE TEMP TABLE measure(name TEXT PRIMARY KEY)")
        db.executemany("INSERT INTO measure VALUES(?)",((n,) for n in names))
        counts=Counter()
        for module,count in db.execute("SELECT node.module,COUNT(*) FROM measure JOIN node USING(name) GROUP BY node.module"):
            family=("arithmetic" if module=="Zeta23Arithmetic" or module.startswith("Zeta23Arithmetic.")
                    else "native" if module=="Zeta23" or module.startswith("Zeta23.")
                    else "direct-window" if module=="Zeta23WindowArithmetic" or module.startswith("Zeta23WindowArithmetic.")
                    else "standard_or_external")
            counts[family]+=count
        counts["missing"]=len(names)-sum(counts.values())
        return dict(counts)

def write_set(out,label,values):
    """Store exact sorted closure memberships in bounded, independently hashed shards."""
    limit=40*1024*1024
    shards=[];stream=None;size=0;count=0;path=None
    try:
        for name in sorted(values):
            raw=canonical({"name":name});require(len(raw)<=limit,"oversized membership row")
            if stream is None or size+len(raw)>limit:
                if stream:
                    stream.close();shards.append({"path":path.name,"sha256":sha(path),"count":count})
                path=out/f"{label}-{len(shards):03d}.jsonl"
                stream=path.open("xb");size=count=0
            stream.write(raw);size+=len(raw);count+=1
    finally:
        if stream:
            stream.close();shards.append({"path":path.name,"sha256":sha(path),"count":count})
    return shards

def shared_core(graph,out):
    roots=load(HERE/"ROOTS.json")["roots"];reports={};sets={}
    missing=graph.missing()
    for row in roots:
        name=row["declaration"]
        if not graph.db.execute("SELECT 1 FROM node WHERE name=?",(name,)).fetchone():
            reports[row["id"]]={"root":name,"status":"MISSING"};continue
        members=graph.closure(name)
        report={"root":name,"count":len(members),"origins":origin_counts(graph,members),
                "status":"COMPLETE_GRAPH_CLOSURE" if graph.check_closed(members) else "INCOMPLETE",
                "shards":write_set(out,row["id"],members)}
        reports[row["id"]]=report
        if row["id"] in TERMINALS and report["status"]=="COMPLETE_GRAPH_CLOSURE":sets[row["id"]]=members
    result={"roots":reports,"proof_acceptance":False}
    if set(("P1","P2","P3"))<=sets.keys():
        triple=[sets[x] for x in ("P1","P2","P3")]
        both=set.intersection(*triple)
        result["common_I_II_III"]={"count":len(both),"shards":write_set(out,"common-I-II-III",both)}
        result["exclusive_I_II_III"]={}
        for k in ("P1","P2","P3"):
            exclusive=sets[k]-set.union(*(sets[j] for j in ("P1","P2","P3") if j!=k))
            result["exclusive_I_II_III"][k]={"count":len(exclusive),"shards":write_set(out,"exclusive-primary-"+k,exclusive)}
        result["union_I_II_III_count"]=len(set.union(*triple))
    result["terminal_comparison_scope"]={"complete_roots":sorted(sets),"missing_or_incomplete":sorted(set(TERMINALS)-set(sets))}
    if set(sets)==set(TERMINALS):
        result["exclusive"]={}
        for k,s in sets.items():
            others=set.union(*(v for j,v in sets.items() if j!=k))
            exclusive=s-others
            result["exclusive"][k]={"count":len(exclusive),"shards":write_set(out,"exclusive-"+k,exclusive)}
        result["union_count"]=len(set.union(*sets.values()))
    costs={}
    for key in ("N6","G13","N12-windows","G25",*[r["id"] for r in roots if r["role"]=="RESEARCH_BASELINE"]):
        r=next((x for x in roots if x["id"]==key),None)
        if not r or reports[key]["status"]!="COMPLETE_GRAPH_CLOSURE":continue
        from .supplier_costs import costs as measure_costs
        try:costs[key]=measure_costs(graph,r["declaration"])
        except (ValueError,OSError,KeyError) as exc:
            costs[key]={"status":"BLOCKED_COST_MEASUREMENT","reason":str(exc)[:1000]}
    result["supplier_costs"]=costs
    return result

def discover(graph,epoch,selected=None,providers=()):
    from .target_freeze import base_targets,freeze
    from .retrieval import retrieve
    from ..opica_composition.contracts import TargetSpec
    contacts=[];frontier=[];results=[]
    for target in base_targets(epoch.get("generation",0)):
        if selected is not None and target["id"] not in selected:continue
        if graph.target_statement(target["root"],target.get("kind","type")) is None:
            results.append({"id":target["id"],"status":"MISSING_TARGET_TYPE"});continue
        try:
            frozen,inventory,grammar,budget,rows_,route_=freeze(graph,epoch,target,providers)
            spec=TargetSpec.from_dict(frozen["target"])
            proposed,complete,provenance=retrieve(inventory,spec,grammar,budget,frozen["expected_expression"])
        except (ValueError,KeyError,TypeError,RuntimeError) as exc:
            results.append({"id":target["id"],"status":"BLOCKED_TARGET_FREEZE_OR_RETRIEVAL","reason":str(exc)[:1500]});continue
        contacts.extend({"target":target["id"],**r} for r in rows_)
        frontier.append(route_)
        results.append({"id":target["id"],"status":"DISCOVERY_RETRIEVAL_ONLY",
                        "target_type_sha256":spec.expected_type_hash,"target":spec.to_dict(),
                        "frozen":frozen,"freeze_sha256":digest(frozen),
                        "candidates":proposed,"bounded_menu_complete":complete,
                        "provenance":provenance,"kernel_qualification":"NOT_EXECUTED"})
    return contacts,frontier,results

def run(inputs,out,history,scope="full"):
    out=safe_output(out);graph=Graph(out/"graph.sqlite")
    try:
        epoch,inventory,lanes=load_lanes(inputs,graph)
        write(out/"EPOCH_MANIFEST.json",epoch)
        require(scope in {"full","frontier","canary"} and ((scope=="canary")== (epoch.get("scope")=="PRODUCTION_CANARY_ONLY")),"mixed discovery scope")
        if scope=="full":require("frontier" not in lanes,"mixed full/frontier discovery")
        if scope=="frontier":require(set(lanes)=={"frontier"},"wrong frontier lane")
        coverage=graph.coverage()
        needed={"roots","propositions","0","1","2","3"} if scope!="canary" else set(load(HERE/"CANARY_TARGETS.json")["compiler_partitions"])|{"propositions"}
        coverage.update({"modules":len(inventory),"lanes":{k:{"complete":v["complete"],"batches":v["batches"]} for k,v in sorted(lanes.items())},
                         "absent_modules":[m for m,r in inventory.items() if r["effective_sha256"] is None],
                         "expected_separate_epoch":[m for m,r in inventory.items() if r["disposition"]=="EXCLUDED_SEPARATE_EPOCH"],
                         "unexpected_missing":[m for m,r in inventory.items() if r["disposition"]=="UNEXPECTED_MISSING"],
                         "complete_local_census":set(lanes)==needed and all(lanes[k]["complete"] for k in needed),
                         "external_original":"OPTIONAL_HISTORICAL_EPOCH_NOT_EXECUTED","proof_acceptance":False})
        from .target_freeze import base_targets
        coverage["proposition_export_complete"]=graph.coverage()["independent_propositions"]==sum(t.get("kind")=="value" for t in base_targets())
        coverage["scope"]=scope
        from .scope_contract import audit
        scope_audit=audit(graph,epoch,scope,inventory)
        write(out/"MANDATORY_SCOPE_AUDIT.json",scope_audit)
        coverage["mandatory_scope_audit"]=scope_audit["status"]
        coverage["complete_graph"]=scope=="full" and scope_audit["status"]=="PASS_MANDATORY_ROOTS_WITHOUT_EXTERNAL_ORIGINAL" and not coverage["unexpected_missing"] and coverage["complete_local_census"] and not coverage["missing_dependency_nodes"] and not coverage["uninspectable_values"] and not coverage["failed_type_exports"]
        write(out/"SOURCE_COVERAGE.json",coverage)
        from .transport import export_graph
        export_graph(graph,out,epoch)
        core=shared_core(graph,out)
        write(out/"SHARED_CORE.json",core)
        write(out/"SUPPLIER_COSTS.json",core["supplier_costs"])
        from .provenance import report as provenance_report
        provenance_report(graph,inventory,out)
        selected=set(load(HERE/"SEARCH_BUDGETS.json")["frontier_targets"]) if scope=="frontier" else None
        contacts,frontier,results=discover(graph,epoch,selected)
        write(out/"FRONTIER_DISPOSITION.json",{"scope":scope,"early":scope=="frontier","targets":[r["id"] for r in results],"full_census":coverage["complete_local_census"],"authority":"BOUNDED_DISCOVERY_ONLY"})
        with (out/"FFBBP_CONTACTS.jsonl").open("xb") as stream:
            for r in contacts:stream.write(canonical(r))
        write(out/"OOL_DISCOVERY_FRONTIER.json",frontier)
        write(out/"CAMPAIGN_RESULTS.json",results)
        write(out/"FALSIFICATION_LEDGER.json",{"excluded_contacts":[r for r in contacts if not r["eligible"]],
               "historical_controls":["U/F/E equivalence","empty predecessor","rate squaring","post-202 parity gap","post-214 sign indefiniteness","K3 finite scope"],
               "scientific_replay":"PENDING","proof_acceptance":False})
        write(out/"QUALIFIED_COMPOSITIONS.json",{"compositions":[],"status":"NOT_QUALIFIED"})
        # Data products are not claim registries; record the exact inputs to the
        # later independently reviewed freeze/qualification transaction.
        write(out/"TARGET_FREEZE_CANDIDATES.json",{"schema":"OPICA_R7_FREEZE_CANDIDATES_V1",
             "epoch":epoch,"targets":[{"id":r["id"],"type_sha256":r["target_type_sha256"],
             "plan_sha256":digest(r),"target":r["target"]} for r in results if "target" in r],
             "approval":"PENDING"})
        write(out/"ROUND7_STATUS.json",{"schema":"OPICA_R7_INITIAL_CAMPAIGN_V1","epoch":epoch,
              "historical_receipts":load(history) if history.is_file() else {"complete":False},
              "source_coverage_complete":coverage["complete_local_census"],"discovery_targets":len(results),
              "full_governed_execution":"PENDING","independent_qualification":"PENDING",
              "acceptance":"OPEN","RH":"OPEN","Step4":"OPEN"})
    finally:
        graph.db.close()
    from .transport import seal
    seal(out)

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("inputs",type=Path);ap.add_argument("out",type=Path)
    ap.add_argument("history",type=Path);ap.add_argument("--scope",choices=["full","frontier","canary"],default="full");a=ap.parse_args();run(a.inputs,a.out,a.history,a.scope)
