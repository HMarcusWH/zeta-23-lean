"""Deterministic target/menu freeze under the sealed R7 reconstruction policy."""
from __future__ import annotations
from types import SimpleNamespace
from .common import HERE,AXIOMS,digest,load,require
from ..opica_composition.contracts import TargetSpec,GrammarProfile,SearchBudget,PER_ATTEMPT_GATES
from ..opica_composition.executor import CALIBRATION_GOLD
from research.RHRC.ffbbp.unified_compression import select
from research.RHRC.ool.unified_discovery_frontier import route

def forbidden_names(graph):
    policy=load(HERE/"TARGETS.json")
    names=[r[0] for r in graph.db.execute("SELECT name FROM node")]
    # Do not assume a namespace is a proof identity. Reverse closure also
    # excludes aliases, and the compiler checks unconditional RH types.
    return (set(policy["forbidden_exact"])|set(CALIBRATION_GOLD)|
            {n for n in names if any(n.startswith(p) for p in policy["forbidden_prefixes"])})

def base_targets(generation=0):
    import os
    doc=load(HERE/("CANARY_TARGETS.json" if os.environ.get("R7_CANARY")=="1" else "TARGETS.json"))
    require(doc["status"]=="FROZEN_ROOT_RECONSTRUCTION_POLICY","unfrozen target policy")
    if generation and os.environ.get("R7_CANARY")=="1":return doc["generation_targets"]
    return doc["targets"]

def freeze(graph,epoch,target,providers=()):
    import os
    require((epoch.get("scope")=="PRODUCTION_CANARY_ONLY")== (os.environ.get("R7_CANARY")=="1"),"canary/production scope mismatch")
    approved={r["id"]:r for r in base_targets(epoch.get("generation",0))}
    require(approved.get(target["id"])==target,"target outside reviewed reconstruction policy")
    root=target["root"];kind=target.get("kind","type");expected=graph.target_statement(root,kind)
    require(expected is not None and (kind=="value" or graph.origin(root) is not None),"missing target type")
    require(set(expected["axioms"])<=AXIOMS,"target baseline has unadmitted axiom")
    forbidden=forbidden_names(graph)|{root,target["exclude_supplier"],*target.get("exclude_suppliers",[])}
    exclusions=graph.excluded()|graph.reverse(forbidden)
    baseline=graph.closure(root) if kind=="type" else set()
    supplier_checks=[]
    for name in sorted({target["exclude_supplier"],*target.get("exclude_suppliers",[])}):
        origin=graph.origin(name)
        supplier_checks.append({"name":name,"origin":list(origin) if origin else None,"in_baseline":name in baseline,
                                "direct_value":name in graph.value_contacts(root) if kind=="type" else None,
                                "disposition":"RESOLVED" if origin else "NOT_EXPORTED_OR_MISSPELLED"})
    # A missing cut is not a mathematical exclusion. Allow explicitly labelled
    # policy-only exclusions without claiming that the baseline used them.
    if kind=="type" and target.get("require_baseline_supplier",False):
        require(all(x["origin"] is not None and x["in_baseline"] for x in supplier_checks),"unresolved baseline supplier")
    config=load(HERE/"SEARCH_BUDGETS.json")
    provider_names=set()
    if providers:
        from .provider_registry import verify_inventory
        verify_inventory(graph,epoch,providers)
        provider_names={r["declaration"] for r in providers if r["origin_target"]!=target["id"]
                         and r["type_sha256"]!=expected["type_sha256"]}
    contacts,admitted,reduction=select(graph,root,exclusions,config["maximum_candidate_menu"],kind=kind,
        preferred=graph.value_contacts(root) if kind=="type" else (),providers=provider_names)
    if "allowed_provider_names" in target:
        require(epoch.get("scope")=="PRODUCTION_CANARY_ONLY","restricted canary menu outside calibration")
        admitted=[r for r in admitted if r["name"] in target["allowed_provider_names"]]
        require({r["name"] for r in admitted}==set(target["allowed_provider_names"]),"actual FFBBP canary donors unavailable")
    if target.get("require_new_provider"):
        require(epoch.get("scope")=="PRODUCTION_CANARY_ONLY" and provider_names,"generation canary needs materialized provider")
        # Reviewed test scope: actual new provider plus an elimination lemma.
        admitted=[r for r in admitted if r["name"] in provider_names or r["name"] in target.get("generation_logical_support",[])]
        require(any(r["name"] in provider_names for r in admitted),"generation canary provider absent from menu")
    table=[{"id":digest({"epoch":epoch,"target":target["id"],"name":r["name"],"module":r["module"]}),
            "declaration":r["name"],"module":r["module"],"role":"constant"} for r in admitted]
    table.sort(key=lambda r:r["id"])
    spec=TargetSpec(target["id"],root,expected["module"],expected["type_sha256"],
           {r["id"]:r["declaration"] for r in table},sorted(AXIOMS),
           sorted({expected["module"],*(r["module"] for r in table)}),
           list(PER_ATTEMPT_GATES),kind,sorted(forbidden))
    grammar=GrammarProfile(sorted(forbidden),[])
    budget=SearchBudget(**config["search"])
    if epoch.get("scope")=="PRODUCTION_CANARY_ONLY":
        from dataclasses import replace
        budget=replace(budget,term_nodes=16384,candidates=4)
    record={"schema":"OPICA_R7_FROZEN_MENU_V1","epoch":epoch,"target_policy":target,
            "target":spec.to_dict(),"constant_table":table,"budget":budget.to_dict(),
            "expected_expression":expected["type_expression"],"statement_digest":digest(expected),
            "eligibility":"FROZEN_BY_REVIEWED_POLICY_REQUIRES_COMPILER_TYPE_REPLAY",
            "reduction":reduction,"supplier_checks":supplier_checks,
            "provider_names":sorted(provider_names&{r["name"] for r in admitted}),
            "comparison":"BASELINE_RECONSTRUCTION" if kind=="type" else "NEW_PROPOSITION_NO_BASELINE"}
    statements=[{"declaration":r["name"],"module":r["module"],"type_expression":r["type_expression"],
                 "type_sha256":r["type_sha256"]} for r in admitted]
    return record,SimpleNamespace(statements=statements),grammar,budget,contacts,route(root,target,contacts,graph)
