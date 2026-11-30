"""Exact selected marginal costs over all direct value children.
A bit per selected obligation plus one for every other child is propagated
over all dependency channels to a fixed point, including structural cycles.
Exclusive membership is not logical necessity.
"""
from collections import deque,Counter
from .common import require
from .resource_guard import remaining
import time

def propagate(adjacency,seeds,selected,seconds=300):
    deadline=time.monotonic()+remaining(seconds)
    masks={};queue=deque();queued=set()
    bit={n:1<<i for i,n in enumerate(selected)};other=1<<len(selected)
    for n in seeds:
        mask=bit.get(n,other);masks[n]=masks.get(n,0)|mask
        if n not in queued:queue.append(n);queued.add(n)
    steps=0
    while queue:
        n=queue.popleft();queued.discard(n);steps+=1
        if steps%4096==0 and time.monotonic()>=deadline:
            return {"status":"RESOURCE_GUARD","measured":[],"unmeasured":list(selected),"steps":steps}
        require(n in adjacency,"incomplete cost adjacency")
        m=masks[n]
        for dst in adjacency[n]:
            old=masks.get(dst,0);new=old|m
            if new!=old:
                masks[dst]=new
                if dst not in queued:queue.append(dst);queued.add(dst)
    counts=Counter(masks.values())
    measured=[{"name":n,"closure_count":sum(v for m,v in counts.items() if m&bit[n]),
        "exclusive_among_all_direct_value_children":counts[bit[n]]} for n in selected]
    return {"status":"COMPLETE_SELECTED_MARGINALS","measured":measured,"steps":steps,"union_count":len(masks)}

def costs(graph,root,selected_cap=24):
    from .common import HERE,load
    direct=sorted(graph.value_contacts(root))
    records=graph.db.execute("SELECT n.name,n.kind,n.visible,n.module FROM edge e JOIN node n ON n.name=e.dst WHERE e.src=? AND e.channel='value_refs' ORDER BY n.name",(root,)).fetchall()
    preferred={n for t in load(HERE/"TARGETS.json")["targets"] for n in [t["root"],t["exclude_supplier"],*t.get("exclude_suppliers",[])]}
    theorems=[r for r in records if r[1]=="THEOREM" and r[2]]
    chosen=sorted(theorems,key=lambda r:(r[0] not in preferred,not r[3].startswith("Zeta23Arithmetic."),r[0]))[:selected_cap]
    selected=[r[0] for r in chosen]
    result={"direct_count":len(direct),"public_theorem_count":len(theorems),"kind_counts":dict(Counter(r[1] for r in records)),
            "selected":selected,"unmeasured":sorted(set(direct)-set(selected)),"authority":"EXACT_SELECTED_VALUE_CONTACTS_NOT_NECESSITY"}
    if not selected:return {**result,"status":"NO_PUBLIC_THEOREM_CONTACTS","measured":[]}
    members=graph.closure_many(direct)
    require(graph.check_closed(members),"incomplete supplier closure")
    adjacency={n:[] for n in members}
    for src,dst in graph.db.execute("SELECT DISTINCT src,dst FROM edge"):
        if src in adjacency:adjacency[src].append(dst)
    m=propagate(adjacency,direct,selected)
    if m["status"]!="COMPLETE_SELECTED_MARGINALS":m["unmeasured"]=direct
    return {**result,**m}
