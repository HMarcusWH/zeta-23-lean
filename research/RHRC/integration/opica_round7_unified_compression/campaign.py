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
    for directory in sorted(inputs.iterdir()):
        if not (directory/"lane.json").is_file():continue
        lane=load(directory/"lane.json")
        require(lane["schema"]=="OPICA_R7_COMPILER_LANE_V1" and lane["proof_acceptance"] is False,"unexpected compiler lane")
        name=lane["lane"];require(name in {"roots","0","1","2","3"} and lane["groups"]==4 and name not in lanes,"invalid or duplicate compiler lane")
        e=load(directory/"epoch.json");require(e==lane["epoch"],"lane epoch mismatch")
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
            require(set(batch["products"])=={"edges.jsonl","types.jsonl","type-failures.jsonl"},"unexpected compiler product set")
            for path,h in batch["products"].items():
                require(sha(base/path)==h,"compiler product hash mismatch")
            graph.add_edges(base/"edges.jsonl");graph.add_types(base/"types.jsonl");graph.add_failures(base/"type-failures.jsonl")
        if name!="roots":
            closure=lane.get("closure")
            if closure and closure["status"] in {"COMPLETE","PARTIAL_VALUES"}:
                require(set(closure["products"])=={"edges.jsonl"} and sha(directory/"closure/edges.jsonl")==closure["products"]["edges.jsonl"],"closure product mismatch")
                graph.add_edges(directory/"closure/edges.jsonl")
            wanted=[m for i,m in enumerate(sorted(inv)) if i%lane["groups"]==int(name)]
            require(len(modules)==len(set(modules)) and set(modules)==set(wanted),"module partition incomplete")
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
        result["exclusive"]={}
        for k,s in sets.items():
            others=set.union(*(v for j,v in sets.items() if j!=k))
            exclusive=s-others
            result["exclusive"][k]={"count":len(exclusive),"shards":write_set(out,"exclusive-"+k,exclusive)}
        result["union_count"]=len(set.union(*sets.values()))
    costs={}
    for key in ("N6","G13","N12-windows","G25"):
        r=next((x for x in roots if x["id"]==key),None)
        if not r or reports[key]["status"]!="COMPLETE_GRAPH_CLOSURE":continue
        direct=[x[0] for x in graph.db.execute("SELECT dst FROM edge WHERE src=? AND channel='value_refs' ORDER BY dst",(r["declaration"],))]
        # Bound marginal calculations; report any omitted obligations explicitly.
        if len(direct)>32:
            costs[key]={"status":"RESOURCE_GUARD","direct_count":len(direct),"unmeasured":direct};continue
        closures={n:graph.closure(n) for n in direct if graph.db.execute("SELECT 1 FROM node WHERE name=?",(n,)).fetchone()}
        costs[key]={"status":"COMPLETE_DIRECT_VALUE_CONTACTS","direct_count":len(direct),"costs":[
            {"name":n,"closure_count":len(s),"exclusive_among_direct_value_children":len(s-set.union(set(),*(v for k,v in closures.items() if k!=n)))}
            for n,s in sorted(closures.items(),key=lambda kv:(-len(kv[1]),kv[0]))]}
    result["supplier_costs"]=costs
    return result

def discover(graph,epoch):
    from ..opica_composition.contracts import TargetSpec,GrammarProfile,SearchBudget,PER_ATTEMPT_GATES
    from ..opica_composition.composition_search import retrieve
    from ..opica_composition.executor import lean_name
    from ..opica_composition.canonical import ContractError
    config=load(HERE/"TARGETS.json");budget_config=load(HERE/"SEARCH_BUDGETS.json")
    names=[r[0] for r in graph.db.execute("SELECT name FROM node")]
    forbidden=set(config["forbidden_exact"])|{n for n in names if any(n.startswith(p) for p in config["forbidden_prefixes"])}
    # All unavailable dependencies and nonstandard axioms exclude affected
    # candidates, including indirect aliases. This is a discovery filter, not
    # an independent kernel qualification or complete semantic RH detector.
    globally_excluded=graph.excluded()|graph.reverse(forbidden)
    all_contacts=[];frontier=[];results=[]
    for target in config["targets"]:
        root=target["root"];expected=graph.statement(root)
        if expected is None:
            results.append({"id":target["id"],"status":"MISSING_TARGET_TYPE"});continue
        banned={root,target["exclude_supplier"]}|forbidden
        excluded=globally_excluded|graph.reverse({root,target["exclude_supplier"]})
        contacts=[];admitted=[]
        limit=budget_config["maximum_candidate_menu"]
        for name,module,score in graph.ranked_contacts(root,limit*8):
            typ=graph.statement(name)
            eligible=(local(module) and not module.startswith(("Zeta23.RHRC.","Zeta23.OPICANativeTerminal."))
                      and name not in excluded and typ is not None and set(typ["axioms"])<=AXIOMS)
            if eligible:
                try: lean_name(name); lean_name(module)
                except ContractError: eligible=False
            row={"target":target["id"],"name":name,"module":module,"overlapping_type_constants":score,
                 "disposition":"ELIGIBLE_FOR_RETRIEVAL" if eligible else "EXCLUDED_OR_INCOMPLETE",
                 "authority":"HEURISTIC_CONTACT_NOT_THEOREM"}
            contacts.append(row)
            if eligible and len(admitted)<limit:
                admitted.append({"declaration":name,"module":module,"type_expression":typ["type_expression"],
                                 "type_sha256":typ["type_sha256"]})
        all_contacts.extend(contacts)
        cid={digest({"epoch":epoch,"target":target["id"],"name":r["declaration"],"module":r["module"]}):r["declaration"] for r in admitted}
        spec=TargetSpec(target["id"],root,expected["module"],expected["type_sha256"],cid,sorted(AXIOMS),
                        sorted({expected["module"],*(r["module"] for r in admitted)}),list(PER_ATTEMPT_GATES),"type",sorted(banned))
        grammar=GrammarProfile(sorted(banned),[])
        budget=SearchBudget(**budget_config["search"])
        candidates,complete,provenance=retrieve(SimpleNamespace(statements=admitted),spec,grammar,budget,expected["type_expression"])
        results.append({"id":target["id"],"status":"DISCOVERY_RETRIEVAL_ONLY",
                        "target_type_sha256":expected["type_sha256"],"target_review":"PENDING_INDEPENDENT_FREEZE",
                        "menu_count":len(admitted),"menu":sorted(cid.items()),"target":spec.to_dict(),
                        "candidates":candidates,"bounded_menu_complete":complete,"provenance":provenance,
                        "kernel_qualification":"NOT_EXECUTED"})
        frontier.append({"target":target["id"],"open_obligation":target["exclude_supplier"],
                         "candidate_contacts":sum(x["disposition"]=="ELIGIBLE_FOR_RETRIEVAL" for x in contacts),
                         "plans":len(candidates),"phase":"DISCOVERY","proof_authority":False})
    return all_contacts,frontier,results

def run(inputs,out,history):
    out=safe_output(out);graph=Graph(out/"graph.sqlite")
    try:
        epoch,inventory,lanes=load_lanes(inputs,graph)
        write(out/"EPOCH_MANIFEST.json",epoch)
        coverage=graph.coverage()
        needed={"roots","0","1","2","3"}
        coverage.update({"modules":len(inventory),"lanes":{k:{"complete":v["complete"],"batches":v["batches"]} for k,v in sorted(lanes.items())},
                         "absent_modules":[m for m,r in inventory.items() if r["effective_sha256"] is None],
                         "complete_local_census":set(lanes)==needed and all(lanes[k]["complete"] for k in needed),
                         "external_original":"SEPARATE_RESOURCE_GATED_EPOCH","proof_acceptance":False})
        coverage["complete_graph"]=coverage["complete_local_census"] and not coverage["missing_dependency_nodes"] and not coverage["uninspectable_values"] and not coverage["failed_type_exports"]
        write(out/"SOURCE_COVERAGE.json",coverage)
        core=shared_core(graph,out)
        write(out/"SHARED_CORE.json",core)
        write(out/"SUPPLIER_COSTS.json",core["supplier_costs"])
        contacts,frontier,results=discover(graph,epoch)
        with (out/"FFBBP_CONTACTS.jsonl").open("xb") as stream:
            for r in contacts:stream.write(canonical(r))
        write(out/"OOL_DISCOVERY_FRONTIER.json",frontier)
        write(out/"CAMPAIGN_RESULTS.json",results)
        write(out/"FALSIFICATION_LEDGER.json",{"excluded_contacts":[r for r in contacts if r["disposition"]!="ELIGIBLE_FOR_RETRIEVAL"],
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

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("inputs",type=Path);ap.add_argument("out",type=Path)
    ap.add_argument("history",type=Path);a=ap.parse_args();run(a.inputs,a.out,a.history)
