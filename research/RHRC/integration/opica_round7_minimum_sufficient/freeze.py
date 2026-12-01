"""Exact independently authored goals, recovered FFBBP menus and arithmetic caps."""
from __future__ import annotations
from dataclasses import replace
from types import SimpleNamespace
from fractions import Fraction
from .policy import read,script,OPEN,policy_digest,PROFILE
from ..opica_round7_unified_compression.common import AXIOMS,require,digest,sha
from ..opica_round7_unified_compression.retrieval import retrieve
from ..opica_composition.contracts import TargetSpec,GrammarProfile,SearchBudget,PER_ATTEMPT_GATES
from ..opica_composition.inventory import expression_hash
from research.RHRC.ffbbp.unified_compression import select

def arithmetic_members(graph,members):
    population={n for n, in graph.db.execute("SELECT name FROM node WHERE module='Zeta23Arithmetic' OR module LIKE 'Zeta23Arithmetic.%'")}
    return set(members)&population

def choose_union(rows,costs,floor,cap,policy,pressure=()):
    """Marginal costs are set union costs, not the sum of donor sizes."""
    require(type(cap)is int and cap>=0 and len(floor)<=cap,"infeasible arithmetic type floor")
    left={r["name"]:r for r in rows};chosen=[];used=set(floor);counts={}
    pressure=set(pressure)
    while left:
        viable=[]
        for n,r in left.items():
            marginal=len(costs[n]-used)
            if len(used)+marginal>cap:continue
            score=max(1,int(r.get("overlap",0))+1)
            family=r.get("family","external")
            if policy=="MARGINAL_COST":
                rank=(marginal!=0,-Fraction(score,max(1,marginal)),marginal,n)
            elif policy=="DIVERSE_INTERFACE":
                rank=(counts.get(family,0),marginal!=0,-Fraction(score,max(1,marginal)),n)
            elif policy=="PRESSURE_POINT":
                rank=(n not in pressure,marginal!=0,-Fraction(score,max(1,marginal)),n)
            else:raise ValueError("unreviewed ablation selection policy")
            viable.append((rank,n,r))
        if not viable:break
        _,n,r=min(viable,key=lambda x:x[0]);left.pop(n)
        chosen.append(n);used.update(costs[n]);family=r.get("family","external");counts[family]=counts.get(family,0)+1
    return chosen,used

def forbidden(graph,target,providers,scope):
    p=read("TARGETS.json")
    prefixes=p["forbidden_prefixes"]
    names={n for n, in graph.db.execute("SELECT name FROM node") if any(n.startswith(x) for x in prefixes)}
    names.update(p["forbidden_exact"]);names.update(target.get("exclude_suppliers",[]));names.add(target["root"])
    require(all(graph.origin(n) is not None for n in target.get("required_denials",[])),"unresolved mandatory independence exclusion")
    permitted=set(target.get("prerequisites",[]))
    # Materialized but not yet admitted wave providers must not leak via the
    # ordinary compiler atlas. They become visible only in the next wave.
    available_modules={r["module"] for r in providers}
    names.update(n for n,m in graph.db.execute("SELECT name,module FROM node WHERE substr(module,1,11)='R8Provider_'")
                 if m not in available_modules)
    for r in providers:
        # Only the reviewed composition may use a terminal-producing conditional.
        if r["target"] in {target["id"],target.get("origin_target")} or r.get("calibration") and scope!="canary" or r.get("terminal_candidate") and r["target"] not in permitted:
            names.add(r["declaration"])
    return sorted(names)

def menu(graph,epoch,target,providers=(),cell=None,reference=None,restricted_modules=None):
    require(epoch["profile"]==PROFILE and epoch["policy_sha256"]==policy_digest(),"MSM policy/epoch differs")
    expected=graph.target_statement(target["root"],target["kind"])
    require(expected and expression_hash(expected["type_expression"])==expected["type_sha256"]
            and set(expected["axioms"])<=AXIOMS,"target compiler body missing or invalid")
    denied=forbidden(graph,target,providers,epoch["msm_scope"])
    excluded=graph.excluded()|graph.reverse(denied)
    if restricted_modules is not None:
        bad={n for n,m in graph.db.execute("SELECT name,module FROM node") if
             (m=="Zeta23" or m.startswith("Zeta23.")) and m not in restricted_modules}
        excluded|=graph.reverse(bad);denied=sorted(set(denied)|bad)
    donor_names={r["declaration"] for r in providers if r["declaration"] not in excluded
                 and r["type_sha256"]!=expected["type_sha256"]}
    preferred=set(target.get("preferred",[]))
    config=read("SEARCH_BUDGETS.json")
    if epoch["msm_scope"]=="canary":
        contacts=[];admitted=[];reduction={"scope":"FIXED_REVIEWED_CANARY"}
        for n in sorted(donor_names):
            r=graph.statement(n)
            if r:admitted.append(r)
    else:
        contacts,admitted,reduction=select(graph,target["root"],excluded,config["maximum_candidate_menu"],
                                          kind=target["kind"],preferred=preferred,providers=donor_names)
    # Force exact named prerequisites into the recovered menu, never by alias.
    needed={r["declaration"] for r in providers if r["target"] in target.get("prerequisites",[])}
    require(not needed&excluded,"qualified prerequisite violates target exclusion")
    by={r["name"]:r for r in admitted}
    for n in sorted(needed):
        row=graph.statement(n);require(row and n in donor_names,"prerequisite compiler atlas unavailable")
        by[n]=row
    by={n:by[n] for n in sorted(by)}
    if len(by)>config["maximum_candidate_menu"]:
        keep=sorted(by,key=lambda n:(n not in needed,n))[:config["maximum_candidate_menu"]]
        by={n:by[n] for n in keep}
    budget_record=None
    floor=graph.closure_many(expected["type_constants"] if target["kind"]=="value" else graph.type_constants(target["root"]))
    require(graph.check_closed(floor),"target structural type closure incomplete")
    require(not floor&set(denied),"target type requires forbidden declaration")
    if cell is not None:
        require(reference is not None and reference["members"],"BLOCKED_BASELINE")
        n,d=cell["cap"]["numerator"],cell["cap"]["denominator"]
        require(type(n)is int and type(d)is int and 0<=n<=d and d>0,"invalid cap fraction")
        cap=len(reference["members"])*n//d
        floor_arith=arithmetic_members(graph,floor)
        if len(floor_arith)>cap:
            return {"id":target["id"],"status":"INFEASIBLE_TYPE_FLOOR","cell":cell,
                    "cap":cap,"type_floor":len(floor_arith),"reference_sha256":reference["sha256"]}
        contact_by={r["name"]:r for r in contacts}
        candidates=[contact_by.get(n,{"name":n,"family":"external","overlap":0}) for n in by]
        costs={}
        for name in by:
            c=graph.closure(name);require(graph.check_closed(c),"donor closure incomplete")
            costs[name]=arithmetic_members(graph,c)
        selected,union=choose_union(candidates,costs,floor_arith,cap,cell["selection"],reference.get("pressure",[]))
        by={n:by[n] for n in selected}
        budget_record={"cell":cell,"cap":cap,"type_floor":len(floor_arith),"reference_sha256":reference["sha256"],
                       "reference_count":len(reference["members"]),"menu_arithmetic_count":len(union),
                       "menu_arithmetic_sha256":digest(sorted(union)),
                       "outside_reference_count":len(union-reference["members"])}
    table=[{"id":digest({"epoch":epoch,"target":target["id"],"name":n,"module":r["module"]}),
            "declaration":n,"module":r["module"],"role":"constant"} for n,r in by.items()]
    table.sort(key=lambda r:r["id"])
    imports=sorted({expected["module"],*(r["module"] for r in table),
                    *(r["module"] for r in providers if r["target"] in target.get("prerequisites",[]))})
    spec=TargetSpec(target["id"],target["root"],expected["module"],expected["type_sha256"],
                    {r["id"]:r["declaration"] for r in table},sorted(AXIOMS),imports,
                    list(PER_ATTEMPT_GATES),target["kind"],denied)
    budget=SearchBudget(**config["search"])
    if cell is not None:budget=replace(budget,candidates=config["ablation_candidates"])
    frozen={"schema":"OPICA_R7_FROZEN_MENU_V1","epoch":epoch,"target_policy":target,"target":spec.to_dict(),
            "constant_table":table,"budget":budget.to_dict(),"expected_expression":expected["type_expression"],
            "statement_digest":digest(expected),"policy_sha256":policy_digest(),"denial_prefixes":read("TARGETS.json")["forbidden_prefixes"],
            "prerequisite_receipts":{r["target"]:r["receipt_sha256"] for r in providers if r["target"] in target.get("prerequisites",[])},
            "ablation":budget_record,"type_floor_sha256":digest(sorted(floor)),
            "projected_native_modules":sorted(restricted_modules) if restricted_modules is not None else None}
    s=script(target["id"])
    if s and cell is None:
        row,path=s
        frozen["support_script"]={"sha256":sha(path),"prerequisites":row["prerequisites"],"path":row["path"]}
    return {"id":target["id"],"status":"FROZEN","frozen":frozen,"freeze_sha256":digest(frozen),
            "contact_count":len(contacts),"contacts":contacts,"reduction":reduction}

def propose(plan,graph,scope):
    if plan["status"]!="FROZEN":return plan
    f=plan["frozen"];spec=TargetSpec.from_dict(f["target"]);b=SearchBudget.from_dict(f["budget"])
    inv=[]
    for c in f["constant_table"]:
        r=graph.statement(c["declaration"])
        require(r and r["module"]==c["module"],"frozen donor missing")
        inv.append({"declaration":r["name"],"module":r["module"],"type_expression":r["type_expression"],"type_sha256":r["type_sha256"]})
    grammar=GrammarProfile(sorted(spec.forbidden_constants),[])
    if scope=="canary":
        proposed=[];complete=True;prov={"stopping_reason":"REVIEWED_FIXED_CANARY","mathematical_exhaustiveness":False}
    else:proposed,complete,prov=retrieve(SimpleNamespace(statements=inv),spec,grammar,b,f["expected_expression"])
    return {**plan,"candidates":proposed,"bounded_menu_complete":complete,"provenance":prov,
            "kernel_qualification":"NOT_EXECUTED"}
