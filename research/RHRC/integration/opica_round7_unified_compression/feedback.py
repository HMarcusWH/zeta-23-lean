"""Bounded research feedback without granting provisional proofs authority.

A stock-replayed candidate may guide search priority, but may not become
an imported theorem. All feedback plans use a strict subset of the same
reviewed constant table and the exact independently frozen target.
"""
from __future__ import annotations
from dataclasses import replace
from types import SimpleNamespace
from .common import require
from ..opica_composition.contracts import TargetSpec, SearchBudget, GrammarProfile
from ..opica_composition.proposals import used_constant_ids
from ..opica_composition.composition_search import retrieve

def next_menu(frozen, inventory, grammar, budget, used, costs, seen, round_index):
    target=TargetSpec.from_dict(frozen["target"])
    approved=target.allowed_constants
    require(set(used)<=set(approved),"feedback escaped frozen constant table")
    # Remove a costly used constant from the next restricted sub-menu.
    # Costs are dependency counts, not a proof of mathematical necessity.
    ranked=sorted(used,key=lambda k:(-costs.get(k,0),k))
    if round_index>=len(ranked):
        return [],{"status":"NO_ADDITIONAL_SUBMENU","excluded":[]}
    excluded={ranked[round_index]}
    allowed={k:v for k,v in approved.items() if k not in excluded}
    if not allowed:
        return [],{"status":"EMPTY_RESTRICTED_SUBMENU","excluded":sorted(excluded)}
    sub=replace(target,allowed_constants=allowed)
    rows=[r for r in inventory.statements if r["declaration"] in allowed.values()]
    sub_inventory=SimpleNamespace(statements=rows)
    proposed,complete,receipt=retrieve(sub_inventory,sub,grammar,budget,frozen["expected_expression"])
    new=[]
    for row in proposed:
        require(set(used_constant_ids(row["term_plan"]))<=set(allowed),"feedback retrieval changed allowlist")
        if row["action_id"] not in seen:
            seen.add(row["action_id"]);new.append(row)
    return new,{"status":"BOUNDED_FEEDBACK_SEARCH","excluded":[approved[k] for k in sorted(excluded)],
                "complete_submenu":complete,"provenance":receipt,"new_plans":len(new),
                "authority":"DISCOVERY_ONLY_NO_PROOF_OBJECT_INJECTION"}

def cross_target_leads(qualified, plans, graph):
    """Trace qualified reconstruction roots forward into reviewed target menus.

    These are actual dependency/target contacts; never silently replace a
    provider with a new proof whose effective source has not been frozen.
    """
    rows=[]
    by={r["id"]:r for r in plans if "frozen" in r}
    for q in qualified:
        root=by.get(q["target"],{}).get("target",{}).get("declaration")
        if not root:continue
        reach=graph.reverse({root}) if graph.origin(root) is not None else set()
        for tid,p in sorted(by.items()):
            if tid==q["target"]:continue
            names=set(p["target"]["allowed_constants"].values())
            downstream=p["target"]["declaration"] in reach
            contacts=sorted(names&reach)
            if downstream or contacts:
                rows.append({"qualified_target":q["target"],"candidate":q["candidate"],
                             "downstream_target":tid,"baseline_depends_on_root":downstream,
                             "admissible_contact_count":len(contacts),"contacts":contacts[:32],
                             "authority":"LEAD_REQUIRES_PROVIDER_OVERLAY_QUALIFICATION"})
    return rows
