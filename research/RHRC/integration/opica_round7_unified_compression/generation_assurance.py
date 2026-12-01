"""Independently replay general generation lineage and materialized proof identities."""
from .common import require, load, digest, sha
from .transport import verify, graph_fingerprint
from .dependency_graph import Graph
from .provider_registry import candidates,provider_identity,verify_inventory
from .qualification_audit import groups, reconcile, stock_receipt
from .research_controller import source
from .named_replay import check_named_replay
from ..opica_composition.inventory import expression_hash

def recipe_pool(products,executions,alternates,early_products=None,early_executions=None,early_alternates=None):
    base,errors=candidates(products,executions,groups(alternates))
    if early_products is not None:
        more,err=candidates(early_products,early_executions,groups(early_alternates),products);errors.extend(err)
        seen={(r["type_sha256"],r["proof_expression_sha256"],r["membership_sha256"]) for r in base}
        for r in more:
            k=(r["type_sha256"],r["proof_expression_sha256"],r["membership_sha256"])
            if k not in seen:base.append(r);seen.add(k)
    return base,errors

def verify_generations(general,report,products,executions,alternates,early_products=None,early_executions=None,early_alternates=None):
    verify(general);verify(products);base=load(products/"EPOCH_MANIFEST.json")
    require(report["epoch"]==base,"general parent epoch differs")
    recipes,errors=recipe_pool(products,executions,alternates,early_products,early_executions,early_alternates)
    require(not errors,"unverified initial provider receipts")
    init=load(general/"INITIAL_PROVIDER_RECIPES.json")
    require(init["epoch"]==base and init["recipes"]==recipes,"initial generation recipe population differs")
    registry=[];prior=base;waves=[];complete=True
    for i,w in enumerate(report["waves"],1):
        require(w["generation"]==i and w.get("epoch") is not None,"general generation evidence incomplete")
        if w.get("rejected"):complete=False
        folder=general/f"generation-{i:02d}";prod=folder/"products";verify(prod)
        require(load(folder/"GENERATION.json")==w,"generation wave receipt differs")
        epoch=load(prod/"EPOCH_MANIFEST.json")
        require(epoch==w["epoch"] and epoch["generation"]==i and epoch["parent_generation_sha256"]==digest(prior),
                "general generation parent differs")
        reg=load(prod/"PROVIDER_REGISTRY.json")["records"]
        require(reg[:len(registry)]==registry,"provider ancestry rewritten")
        new=reg[len(registry):]
        require([r["declaration"] for r in new]==w["providers"],"new provider population differs")
        by={provider_identity(r):r for r in recipes}
        g=Graph(prod/"graph.sqlite",existing=True)
        try:
            require(graph_fingerprint(g)==load(prod/"GRAPH_FINGERPRINT.json")["sha256"],"general graph differs")
            verify_inventory(g,epoch,reg)
            for r in new:
                recipe=r["recipe"];require(by.get(r["id"])==recipe,"unqualified origin recipe")
                work=folder/("provider-"+r["id"][:32])/"materialized"
                require(load(work/"PROVIDER.json")==r,"materialization receipt differs")
                body=source(recipe["frozen"],recipe["plan"],result_name=r["declaration"])
                a,m=stock_receipt(work/"producer",body,r["module"])
                b,n=stock_receipt(work/"independent",body,r["module"])
                require(a==b and m==n and digest(a)==r["fresh_stock_receipt_sha256"]
                        and digest(sorted(m-{r["declaration"]}))==recipe["membership_sha256"]
                        and g.closure(r["declaration"])==m,"materialized provider proof/closure differs")
                transport=check_named_replay(a,r["declaration"],recipe["compiler_result_sha256"],
                                             recipe["proof_expression_sha256"],recipe["type_sha256"])
                require(transport==r["named_replay_transport"]==load(work/"NAMED_REPLAY_TRANSPORT.json"),
                        "named replay transport receipt differs")
        finally:g.db.close()
        audit=reconcile(prod,folder/"executions",[folder/"alternate"])
        require(not audit["errors"],"generation qualification artifacts differ")
        verified=[v["record"] for v in audit["records"] if set(v["record"]["closure"]["provider_nodes"])&set(w["providers"])]
        require(sorted(verified,key=lambda r:(r["target"],r["candidate"]))==
                sorted(w["qualified_using_new_provider"],key=lambda r:(r["target"],r["candidate"])),
                "new provider usage proof set differs")
        require(set(w["attempted"])==set(audit["received_lanes"]),"generation executed target denominator differs")
        if not all(x["status"]=="QUALIFIED" for x in audit["dispositions"]):complete=False
        plans=load(prod/"CAMPAIGN_RESULTS.json")
        if {x["id"] for x in plans if x.get("candidates")}!=set(w["attempted"]):complete=False
        recipes,errors=candidates(prod,folder/"executions",[folder/"alternate"])
        require(not errors,"new generation recipe evidence differs")
        used={(r["target"],r["candidate"]) for r in verified}
        recipes=[r for r in recipes if (r["origin_target"],r["candidate"]) in used]
        registry=reg;prior=w;waves.append({"generation":i,"providers":len(new),"qualified":len(verified),"receipt":digest(w)})
    require(registry==report["registry"],"final provider registry differs")
    require(report["stopping_reason"]!="NO_QUALIFIED_PROVIDERS" or not init["recipes"],"empty generation claim differs")
    return {"status":"PASS_EXACT_GENERATION_RECONCILIATION","waves":waves,
            "initial_recipe_count":len(init["recipes"]),"registry_sha256":digest(registry),
            "complete_population":complete,"RH":"OPEN"}
