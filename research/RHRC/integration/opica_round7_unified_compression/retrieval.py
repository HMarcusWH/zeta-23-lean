"""R7 goal-first successor; historical OPICA retrieval stays byte-frozen.

A cheap application-only search precedes the more expensive packet search.
Both search only approved compiler DAGs and emit the same restricted grammar.
Neither provides proof authority. Preserve already found plans on exhaustion.
"""
from __future__ import annotations
from dataclasses import replace
import time
from ..opica_composition import composition_search as core
from ..opica_composition.canonical import require,digest,ContractError
from ..opica_composition.inventory import expression_hash
from ..opica_composition.proposals import validate_plan

class GoalFirst(core._Search):
    def solve(self,goal,locals_,depth=0,substitution=None,seen=frozenset(),
              eliminated=frozenset(),wanted=None,facts_only=False):
        if not self.tick():return
        if depth>self.budget.term_depth:
            self.exhausted=True;return
        subst={} if substitution is None else dict(substitution)
        goal=core._resolve(goal,subst)
        fingerprints={}
        key=(core._fingerprint(goal,fingerprints),
             tuple(core._fingerprint(f.type,fingerprints) for f in locals_),
             core._fingerprint(core._resolve(wanted,subst),fingerprints) if wanted is not None else None)
        if key in seen:return
        seen=seen|{key}
        if goal[0]=="forall":
            slot=len(locals_)
            local=core._Fact({"tag":"local","binder_slot":slot},("local",slot),goal[2])
            for body,new in self.solve(core.instantiate(goal[3],local.term),(*locals_,local),depth+1,subst,seen,eliminated):
                yield core._Fact({"tag":"lambda","body":body.plan},("lam",goal[1],goal[2],body.term),goal),new
            return
        # First discharge explicit arguments using rigid local facts.
        for fact in locals_:
            if not self.tick():return
            if fact.type[0]=="forall":
                yield from self.apply(fact,goal,locals_,depth,subst,seen,eliminated,wanted)
            else:
                updated=dict(subst)
                if core.unify(fact.type,goal,updated) and (wanted is None or core.unify(fact.term,wanted,updated)):
                    yield fact,updated
        if facts_only:return
        # Never enumerate a packet with an unconstrained result before trying
        # the actual goal. In particular a conjunction introduction has its
        # two proposition parameters determined by the requested conjunction.
        head,_=core._head(goal)
        for fact in self.constants:
            if not self.tick():return
            result=fact.type
            while result[0]=="forall":result=result[3]
            candidate_head,_=core._head(result)
            if head[0]==candidate_head[0]=="const" and head!=candidate_head:continue
            yield from self.apply(fact,goal,locals_,depth,subst,seen,eliminated,wanted)

def retrieve(inventory,target,grammar,budget,expected_expression,statements=(),proof_constants=()):
    require(expression_hash(expected_expression)==target.expected_type_hash,"search target expression differs from frozen target")
    forbidden=set(grammar.excluded_declarations)|set(target.forbidden_constants or [])|{target.declaration}
    rows={}
    for row in [*inventory.statements,*statements]:
        name=row["declaration"]
        if name not in target.allowed_constants.values() or name in forbidden:continue
        require(expression_hash(row["type_expression"])==row["type_sha256"],"retrieval statement digest differs")
        if name in rows:
            require(rows[name]["type_sha256"]==row["type_sha256"] and rows[name]["module"]==row["module"],"conflicting retrieval contracts")
        rows[name]=row
    from .resource_guard import remaining
    start=time.monotonic()
    operation_wall=remaining(budget.wall_seconds)
    operation_deadline=start+operation_wall
    short=replace(budget,term_depth=min(12,budget.term_depth),term_nodes=max(1,min(4096,budget.term_nodes//3)),
                  wall_seconds=max(1,budget.wall_seconds//3),cpu_seconds=min(budget.cpu_seconds,max(1,budget.wall_seconds//3)))
    total_work=min(4000000,budget.term_nodes*2048)
    guard={"used":0,"maximum":max(1,total_work//3),"deadline":min(operation_deadline,start+short.wall_seconds)}
    token=core._WORK.set(guard)
    candidates=[];seen=set();search=None;stopped=False;operational_stop=False
    proofs=set(proof_constants)|{p for row in rows.values() for p in row.get("proof_constants",[])}
    try:
        constants=[core._Fact({"tag":"const","constant_id":cid},("const",name),
                       core.decode(rows[name]["type_expression"],proof_constants=proofs))
                   for cid,name in sorted(target.allowed_constants.items()) if name in rows]
        ty=core.decode(expected_expression,proof_constants=proofs);locals_=[]
        while ty[0]=="forall":
            slot=len(locals_);local=core._Fact({"tag":"local","binder_slot":slot},("local",slot),ty[2])
            locals_.append(local);ty=core.instantiate(ty[3],local.term)
        search=GoalFirst(constants,short)
        for fact,_ in search.solve(ty,tuple(locals_)):
            try:validate_plan(fact.plan,budget)
            except ContractError:stopped=True;continue
            key=digest(fact.plan,domain="OPICA_BOUNDED_COMPOSITION_PLAN_V1")
            if key in seen:continue
            seen.add(key)
            candidates.append({"action_id":key,"declaration":None,"term_plan":fact.plan,
                "scientific_scope":"R7_GOAL_DIRECTED_RETRIEVAL_NOT_PROOF"})
            if len(candidates)>=budget.candidates:stopped=True;break
    except core._ResourceStop:
        stopped=True;operational_stop=guard["used"]<=guard["maximum"]
    except RecursionError:
        stopped=True;operational_stop=True
    finally:core._WORK.reset(token)
    quick={"states":search.states if search else None,"type_work_units":guard["used"],
           "stopped":stopped or search is None or search.exhausted,"candidates":len(candidates)}
    # The historical packet search remains a second bounded lane. Its
    # exhaustion cannot erase candidates obtained by the goal-first lane.
    states_left=max(0,budget.term_nodes-(search.states if search else short.term_nodes))
    fallback={"stopping_reason":"NOT_RUN_BUDGET"};complete=False
    if not operational_stop and states_left>0 and len(candidates)<budget.candidates:
        rest=replace(budget,term_nodes=states_left,candidates=budget.candidates)
        guard2={"used":0,"maximum":max(1,total_work-guard["used"]),"deadline":operation_deadline}
        token2=core._WORK.set(guard2);second=None;second_stopped=False;second_count=0
        try:
            constants=[core._Fact({"tag":"const","constant_id":cid},("const",name),
                core.decode(rows[name]["type_expression"],proof_constants=proofs))
                for cid,name in sorted(target.allowed_constants.items()) if name in rows]
            ty=core.decode(expected_expression,proof_constants=proofs);locals_=[]
            while ty[0]=="forall":
                slot=len(locals_);local=core._Fact({"tag":"local","binder_slot":slot},("local",slot),ty[2])
                locals_.append(local);ty=core.instantiate(ty[3],local.term)
            second=core._Search(constants,rest)
            for fact,_ in second.solve(ty,tuple(locals_)):
                try:validate_plan(fact.plan,budget)
                except ContractError:second_stopped=True;continue
                key=digest(fact.plan,domain="OPICA_BOUNDED_COMPOSITION_PLAN_V1")
                if key in seen:continue
                seen.add(key);second_count+=1
                candidates.append({"action_id":key,"declaration":None,"term_plan":fact.plan,
                    "scientific_scope":"R7_BOUNDED_PACKET_RETRIEVAL_NOT_PROOF"})
                if len(candidates)>=budget.candidates:second_stopped=True;break
        except core._ResourceStop:
            second_stopped=True;operational_stop=guard2["used"]<=guard2["maximum"]
        except RecursionError:
            second_stopped=True;operational_stop=True
        finally:core._WORK.reset(token2)
        complete=not (second_stopped or second is None or second.exhausted)
        fallback={"states":second.states if second else None,"type_work_units":guard2["used"],
                  "candidates":second_count,"stopping_reason":"SEARCH_MENU_ENUMERATED" if complete else "RESOURCE_EXHAUSTED"}
    return candidates,complete and not operational_stop,{"algorithm":"R10_FIXED_LOGICAL_BUDGET_RETRIEVAL_V1",
        "goal_first":quick,"historical":fallback,"target_sha256":target.expected_type_hash,
        "logical_budget":{"states":budget.term_nodes,"type_work":total_work,"candidates":budget.candidates},
        "operational_stop":operational_stop,
        "stopping_reason":"OPERATIONAL_INTERRUPTION" if operational_stop else "SEARCH_MENU_ENUMERATED" if complete else "RESOURCE_EXHAUSTED",
        "mathematical_exhaustiveness":False,"kernel_acceptance":False}
