"""R7 retrieval and full-information recovery. No heuristic contact is proof."""
from __future__ import annotations
from collections import defaultdict
import re
from research.RHRC.integration.opica_round7_unified_compression.common import AXIOMS, digest, local, require
from research.RHRC.integration.opica_composition.inventory import expression_hash,validate_telescope
from research.RHRC.integration.opica_composition.executor import lean_name
from research.RHRC.integration.opica_composition.canonical import ContractError

def family(module):
    if module=="Zeta23Arithmetic" or module.startswith("Zeta23Arithmetic."): return "arithmetic"
    if module=="Zeta23WindowArithmetic" or module.startswith("Zeta23WindowArithmetic."): return "direct"
    if module=="Zeta23" or module.startswith("Zeta23."): return "native"
    return "external"

def reduce_signature(row):
    # Coarse representation only. Count collisions against exact full DAGs.
    binders=row["outer_telescope"]
    return {"arity":len(binders),"roles":[[x["binder_info"],x["domain_is_prop"],x["class_name"]] for x in binders]}

def recover(graph, name, module):
    row=graph.statement(name)
    require(row is not None and row["module"]==module,"missing exact full contract")
    require(expression_hash(row["type_expression"])==row["type_sha256"],"type substitution")
    validate_telescope(row["type_expression"],row["outer_telescope"])
    return row

def select(graph,root,excluded,limit,*,kind="type",preferred=(),providers=()):
    require(0<limit<=1024,"bounded menu required")
    expected=graph.target_statement(root,kind);require(expected is not None,"unknown target type")
    constants=expected.get("type_constants") if kind=="value" else None
    contacts=[];by_family=defaultdict(list);fibers=defaultdict(list)
    candidates={n:(n,m,s) for family_ in ("native","arithmetic","direct")
                for n,m,s in graph.ranked_contacts(root,limit*8,family=family_,constants=constants)}
    from research.RHRC.integration.opica_round7_unified_compression.common import HERE,load
    support=set(load(HERE/"LOGICAL_SUPPORT.json")["names"])
    providers=set(providers)
    preferred=set(preferred)|support|providers
    # Explicit value children from the actual theorem body get a separate
    # retrieval lane; similarity alone can miss the load-bearing arithmetic.
    for n in sorted(preferred):
        r=graph.statement(n)
        if r is not None:
            candidates.setdefault(n,(n,r["module"],0))
    for name,module,overlap in sorted(candidates.values(),key=lambda x:(x[0] not in preferred,-x[2],x[0])):
        row=graph.statement(name)
        allowed=(local(module) and not module.startswith(("Zeta23.RHRC.","Zeta23.OPICANativeTerminal."))) or name in support or name in providers
        eligible=allowed and name not in excluded and row is not None and set(row["axioms"])<=AXIOMS
        if eligible:
            try:lean_name(name);lean_name(module)
            except ContractError:eligible=False
        rec={"name":name,"module":module,"family":family(module),"overlap":overlap,
             "eligible":bool(eligible),"authority":"CONTACT_NOT_THEOREM"}
        if eligible:
            row=recover(graph,name,module)
            key=digest(reduce_signature(row));fibers[key].append((name,row["type_sha256"]))
            rec["type_sha256"]=row["type_sha256"];rec["reduced_signature"]=key
            by_family[family(module)].append((rec,row))
        contacts.append(rec)
    # Stratified interleaving guarantees that available donor/native contacts
    # are not entirely displaced by generic high-frequency native constants.
    admitted=[];used=set()
    strata=[by_family[k] for k in ("arithmetic","native","direct","external")]
    for i in range(max((len(s) for s in strata),default=0)):
        for s in strata:
            if i<len(s) and len(admitted)<limit:
                contact,row=s[i]
                if contact["name"] in used:continue
                used.add(contact["name"]);admitted.append(row)
    collisions=[{"signature":k,"members":[n for n,_ in vals],"distinct_types":len({t for _,t in vals})}
                for k,vals in sorted(fibers.items()) if len({t for _,t in vals})>1]
    return contacts,admitted,{"fibers":len(fibers),"collisions":collisions,
           "full_contract_recovery":len(used),"authority":"RETRIEVAL_ONLY"}
