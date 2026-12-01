"""Finite, fair qualification schedule, separate from search exhaustiveness."""
from collections import defaultdict
from .common import require
PRIORITY=("proof-iv","native-weighted-cut","star-lower","star-upper","prime-error-upper",
          "principal-upper","short-covolume","long-covolume","polar-window","r001-growth")
def schedule(rows,cap,per_target):
    require(type(cap)is int and type(per_target)is int and 0<cap<=10000 and 0<per_target<=100,"invalid qualification caps")
    by=defaultdict(list);seen=set()
    for r in rows:
        key=(r["target"],r["candidate"])
        require(key not in seen,"duplicate qualification candidate");seen.add(key)
        by[r["target"]].append(r)
    order=sorted(by,key=lambda n:(PRIORITY.index(n) if n in PRIORITY else len(PRIORITY),n))
    for n in order:
        by[n].sort(key=lambda r:(r["status"] not in {"STOCK_REPLAY_NEW_PROPOSITION","STOCK_REPLAY_NEW_CONDITIONAL","STOCK_REPLAY_ALTERNATIVE_TERMINAL"},
              not r["closure"]["strict_reduction"],r["closure"]["candidate_count"],r["candidate"]))
    ranked=[by[n][i] for i in range(max(map(len,by.values()),default=0)) for n in order if i<len(by[n])]
    planned=[];deferred=[];counts=defaultdict(int)
    for row in ranked:
        t=row["target"]
        if len(planned)<cap and counts[t]<per_target:
            planned.append(row);counts[t]+=1
        else:deferred.append(row)
    return planned,deferred,{"input_count":len(rows),"planned_count":len(planned),"deferred_count":len(deferred),
        "per_target":dict(counts),"global_cap":cap,"per_target_cap":per_target,
        "planned":[[r["target"],r["candidate"]] for r in planned],
        "deferred":[[r["target"],r["candidate"]] for r in deferred],"authority":"SCHEDULING_NOT_QUALIFICATION"}
