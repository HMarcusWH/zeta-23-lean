"""Independent exchange-wave replay; exact input registry, proof sources and lineage."""
from pathlib import Path
import argparse
import hashlib
import shutil
import tempfile
from .policy import OPEN,read,targets
from .compiler import check_graph
from .execution_context_v4 import provider_context,verify_context,reconcile_conditions,accounted,admit_wave
from .ordinary_audit_v4 import reconcile_ordinary
from .evidence_v2 import verify_lane_provider
from .dispositions_v2 import complete_search
from ..opica_round7_unified_compression.common import HERE as BASE,load,require,digest,sha,write,safe_output
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.transport import verify,seal
from ..opica_round7_unified_compression.qualification_audit import reconcile,groups,stock_receipt
from ..opica_round7_unified_compression.provider_registry import eligible,provider_identity
from ..opica_round7_unified_compression.journal_adapter import verify_execution
from ..opica_round7_unified_compression.research_controller import source as base_source
from ..opica_round7_unified_compression.named_replay import check_named_replay
from ..opica_round7_unified_compression.compiler_export import parse_log

def wave_goals(generation):
    cfg=read("SEARCH_BUDGETS.json")["general_provider"]
    require(type(generation)is int and 1<=generation<=cfg["generations"],"unreviewed exchange generation")
    base=[]
    for t in load(BASE/"TARGETS.json")["targets"]:
        if t.get("terminal_candidate") or t.get("calibration"):continue
        base.append({**t,"id":"exchange-v10-"+t["id"],"kind":t.get("kind","type"),
                     "prerequisites":[],"exclude_suppliers":sorted(set(t.get("exclude_suppliers",[]))|{t["exclude_supplier"]}),
                     "required_denials":[],"calibration":False,"terminal_candidate":False})
    msm=[{**t,"id":"exchange-msm-"+t["id"],"origin_target":t["id"]} for t in targets() if not t["calibration"] and not t["terminal_candidate"] and not t["prerequisites"]]
    return (base[(generation-1)*3:generation*3]+msm[(generation-1)*3:generation*3])[:cfg["targets_per_generation"]]

def base_recipe_pool(base,executions,alternates):
    """Derive eligible origins from actual stock and independently audited alternate receipts."""
    verify(base);epoch=load(base/"EPOCH_MANIFEST.json")
    audit=reconcile(base,executions,groups(alternates))
    require(not audit["errors"],"base provider proof reconciliation failed")
    require(audit["received_lanes"]==audit["expected_lanes"],"base provider lane population incomplete")
    plans={r["id"]:r for r in load(base/"CAMPAIGN_RESULTS.json")}
    stocks={}
    for folder in sorted(executions.iterdir()):
        if not folder.is_dir():continue
        ex=verify_execution(folder,epoch)
        for r in ex["outcomes"]:
            if not r["status"].startswith("STOCK_REPLAY_"):continue
            k=(r["target"],r["candidate"]);require(k not in stocks,"duplicate stock provider origin")
            stocks[k]=r
    recipes=[];excluded=[]
    for item in audit["records"]:
        q=item["record"];p=plans[q["target"]];t=p["frozen"]["target_policy"]
        if t.get("terminal_candidate") or t.get("calibration"):
            excluded.append({"target":q["target"],"candidate":q["candidate"],"reason":"TERMINAL_OR_CALIBRATION"})
            continue
        recipes.append(eligible(stocks[(q["target"],q["candidate"])],q,p,epoch))
    recipes.sort(key=lambda r:(r["frozen"]["target"]["target_kind"]!="value",r["origin_target"],r["candidate"]))
    return recipes,{"epoch":epoch,"audit_sha256":digest(audit),"excluded":excluded,
                    "complete_qualification":audit["complete"],"recipes_sha256":digest(recipes)}

def imported_record(r,recipe,epoch):
    return {**r,"target":"v10-"+r["origin_target"],"calibration":False,"terminal_candidate":False,
            "receipt_sha256":recipe["qualification_sha256"],"proof_sha256":recipe["proof_expression_sha256"],
            "membership_sha256":recipe["membership_sha256"],"epoch":epoch,"authority":"FRESH_V10_RECONSTRUCTION"}

def verify_base_provider(work,record,recipe,epoch,graph):
    pid=provider_identity(recipe);module="R8Provider_"+pid[:32];decl=module+".result"
    raw=load(work/"PROVIDER.json")
    require(record==imported_record(raw,recipe,epoch) and raw["recipe"]==recipe
            and raw["id"]==pid and raw["module"]==module and raw["declaration"]==decl
            and raw["generation"]==1 and raw["origin_target"]==recipe["origin_target"]
            and raw["parents"]==[] and raw["status"]=="QUALIFIED_MATERIALIZED"
            and raw["type_sha256"]==recipe["type_sha256"] and raw["RH"]=="OPEN"
            and graph.origin(decl) is None,"base provider identity differs")
    body=base_source(recipe["frozen"],recipe["plan"],result_name=decl)
    a,mem=stock_receipt(work/"producer",body,module);b,n=stock_receipt(work/"independent",body,module)
    require(a==b and mem==n and digest(a)==raw["fresh_stock_receipt_sha256"]
            and digest(sorted(mem-{decl}))==recipe["membership_sha256"],"base provider raw proof differs")
    tr=check_named_replay(a,decl,recipe["compiler_result_sha256"],recipe["proof_expression_sha256"],recipe["type_sha256"])
    require(tr==raw["named_replay_transport"]==load(work/"NAMED_REPLAY_TRANSPORT.json"),"base named replay differs")
    expected=base_source(recipe["frozen"],recipe["plan"],result_name=decl,write_members=False)
    require(hashlib.sha256(expected.encode("utf-8")).hexdigest()==raw["source_sha256"],"base materialized source differs")
    exp=work/"export"
    with tempfile.TemporaryDirectory(prefix="msm-v10-provider-") as tmp:
        tmp=Path(tmp);p=parse_log(exp/"compiler.log",tmp,[(decl,module)],True)
        require(p["type_failures"]==0 and p["uninspectable_values"]==0
                and all(sha(exp/name)==value for name,value in p["products"].items()),"base provider compiler export differs")
        graph.add_edges(tmp/"edges.jsonl");graph.add_types(tmp/"types.jsonl");graph.add_failures(tmp/"type-failures.jsonl")
    require(graph.closure(decl)==mem and graph.check_closed(mem)
            and graph.statement(decl)["type_sha256"]==recipe["type_sha256"]
            and not any(x.startswith("R8Provider_") for x in mem-{decl})
            and raw["expanded_closure_count"]==len(mem)-1,"base provider actual closure differs")
    return record

def verify_exchange(shared,base,executions,alternates,archives,exchange,out):
    from .harvest import proof
    e=check_graph(shared);verify(exchange);report=load(exchange/"MSM_PROVIDER_EXCHANGE.json")
    require(report["epoch"]==e and report["claims"]==OPEN and not report["errors"],"exchange producer incomplete")
    lanes={}
    for path in sorted(archives.iterdir()):
        if not (path/"MSM_LANE.json").is_file():continue
        verify(path);r=load(path/"MSM_LANE.json")
        require(r["epoch"]==e and r["lane"] not in lanes,"exchange parent lane identity differs")
        lanes[r["lane"]]=(path,r)
    ordinary,_,origins=reconcile_ordinary(shared/"graph.sqlite",lanes,proof,include_composition=False)
    parent_accounting=reconcile_conditions(ordinary,{t["id"]:t for t in targets() if t["id"]!="s1-composed-rh"})
    recipes,pool=base_recipe_pool(base,executions,alternates)
    require(report["base_pool"]==pool and report["base_recipes_sha256"]==digest(recipes),"exchange origin pool differs")
    cfg=read("SEARCH_BUDGETS.json")["general_provider"]
    checked=[];qualified=[]
    with tempfile.TemporaryDirectory(prefix="msm-exchange-audit-") as tmp:
        path=Path(tmp)/"graph.sqlite";shutil.copyfile(shared/"graph.sqlite",path)
        graph=Graph(path,existing=True)
        try:
            restored=[];pending=dict(origins)
            while pending:
                available={p["target"] for p in restored};decls={p["declaration"] for p in restored}
                ready=[k for k,(folder,row,lane) in pending.items()
                       if set(row["target"].get("prerequisites",[]))<=available and set(row["provider"]["parents"])<=decls]
                require(ready,"exchange parent cycle or missing source")
                for k in sorted(ready,key=lambda k:(pending[k][1]["provider"]["generation"],k)):
                    folder,row,_=pending.pop(k)
                    restored.append(verify_lane_provider(folder,row,graph,restored,provider_work=exchange/"msm-providers"/k))
            providers=[r for r in restored if not r["calibration"] and not r["terminal_candidate"]]
            expected=recipes[:cfg["providers_per_generation"]]
            require(len(report["v10_imported"])==len(expected),"base imported provider denominator differs")
            for rec,recipe in zip(report["v10_imported"],expected):
                providers.append(verify_base_provider(exchange/("base-"+provider_identity(recipe))/"provider",rec,recipe,e,graph))
            require(report["initial_context"]==provider_context(providers),"exchange initial registry differs")
            require(len(report["waves"])==cfg["generations"],"exchange generation denominator differs")
            complete=True
            for i,w in enumerate(report["waves"],1):
                goals=wave_goals(i);context=provider_context(providers)
                require(w["generation"]==i and w["input_context"]==context
                        and [r["id"] for r in w["records"]]==[t["id"] for t in goals],"exchange wave scope differs")
                if not providers:
                    require(all(r["status"]=="CONDITIONAL_NO_QUALIFIED_PROVIDERS" and r["target"]==t
                                for t,r in zip(goals,w["records"])) and not w["new_providers"],
                            "empty provider wave claimed execution")
                    # The combined base campaign gate separately establishes
                    # that the upstream bounded searches actually completed.
                    complete=complete and pool["complete_qualification"] and all(accounted(r) for r in parent_accounting.values())
                    checked.append({"generation":i,"status":"CONDITIONAL_NO_PROVIDERS","targets":len(goals)})
                    continue
                new=[]
                for t,r in zip(goals,w["records"]):
                    if r["status"]=="DEFERRED_CONFIGURED_BUDGET":
                        complete=False;continue
                    folder=exchange/(str(i)+"-"+t["id"])
                    verify_context(r,t,providers)
                    # Verify every target against the same wave-start graph.
                    p=proof(folder,r,graph,providers=providers)
                    if p:qualified.append(p)
                    complete=complete and complete_search(r)
                    if r.get("provider"):new.append((folder,r))
                require(len(new)<=cfg["providers_per_generation"] and w["new_providers"]==[r["provider"]["declaration"] for _,r in new],
                        "exchange wave provider output denominator differs")
                # Only after all searches have been verified do newly
                # qualified providers enter the next generation's graph.
                staged=[]
                for folder,r in new:
                    # Same-wave parents are forbidden by the exact prior
                    # registry passed here; graph insertion itself is not admission.
                    staged.append(verify_lane_provider(folder,r,graph,providers))
                admit_wave(providers,staged)
                providers.extend(staged)
                checked.append({"generation":i,"status":"RECONCILED","targets":len(goals),"providers":len(staged)})
            require(report["final_context"]==provider_context(providers),"exchange final registry differs")
        finally:graph.db.close()
    out=safe_output(out)
    receipt={"schema":"OPICA_MSM_EXCHANGE_AUDIT_V1","epoch":e,"exchange_sha256":sha(exchange/"TRANSPORT_MANIFEST.json"),
             "graph_sha256":sha(shared/"TRANSPORT_MANIFEST.json"),"base_sha256":sha(base/"TRANSPORT_MANIFEST.json"),
             "parent_sha256":{k:sha(v[0]/"TRANSPORT_MANIFEST.json") for k,v in sorted(lanes.items())},
             "pool_sha256":digest(pool),"waves":checked,"qualified":qualified,
             "complete":bool(complete),"claims":OPEN}
    write(out/"EXCHANGE_AUDIT.json",receipt);seal(out)
    require(complete,"independent exchange execution incomplete")
    return receipt

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for n in ("shared","base","executions","alternates","archives","exchange","out"):a.add_argument(n,type=Path)
    x=a.parse_args();verify_exchange(x.shared,x.base,x.executions,x.alternates,x.archives,x.exchange,x.out)
