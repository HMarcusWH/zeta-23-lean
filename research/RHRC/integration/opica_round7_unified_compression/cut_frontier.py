"""Measure exact qualified dependency cuts and provenance. No global minimality claim."""
from collections import Counter,deque
from .common import HERE, load, require, digest, write, EDGES
from .dependency_graph import Graph
from .transport import verify,graph_fingerprint
from .scope_contract import optional_module,policy

def population(module,classes):
    if module in classes:return classes[module]
    if module.startswith("R8Provider_"):return "QUALIFIED_NAMED_PROVIDER_EXPAND_BODY"
    return "U_UNRESOLVED_COMPILER_MODULE"

def crossing(graph,seeds,origins):
    def donor(n):
        m=origins.get(n,"")
        return m=="Zeta23Arithmetic" or m.startswith("Zeta23Arithmetic.")
    out=[];seen=set();queue=deque()
    for channel,names in seeds.items():
        for n in names:
            if donor(n):out.append({"from":"CANDIDATE_ROOT","to":n,"channel":channel})
            elif n not in seen:seen.add(n);queue.append(n)
    while queue:
        n=queue.popleft()
        for d,c in graph.db.execute("SELECT dst,channel FROM edge WHERE src=? ORDER BY dst,channel",(n,)):
            if donor(d):out.append({"from":n,"to":d,"channel":c})
            elif d not in seen:seen.add(d);queue.append(d)
    return [{"from":a,"to":b,"channel":c} for a,b,c in sorted({(x["from"],x["to"],x["channel"]) for x in out})]

def pareto(records):
    axes=lambda x:(x["candidate_populations"].get("A_ATTRIBUTED_COMPACT",0),
                   x["expanded_candidate_count"],x["unresolved_count"])
    return [x for x in records if not any(all(a<=b for a,b in zip(axes(y),axes(x))) and axes(y)!=axes(x)
                                         for y in records)]

def build(products,out,epoch):
    verify(products)
    union=load(out/"QUALIFIED_PROOF_UNION.json");require(union["epoch"]==epoch,"cut union source differs")
    provenance=load(products/"PREIMPORT_PROVENANCE.json")
    require(provenance["current"]=={k:epoch[k] for k in ("head","tree")},"cut provenance source differs")
    classes={r["module"]:r["population"] for r in provenance["module_inventory"]}
    roots={r["id"]:r for r in load(HERE/"TARGETS.json")["targets"]}
    graph=Graph(products/"graph.sqlite",existing=True)
    results=[];errors=[];p=policy()
    try:
        require(graph_fingerprint(graph)==load(products/"GRAPH_FINGERPRINT.json")["sha256"],"cut graph identity differs")
        origins=dict(graph.db.execute("SELECT name,module FROM node"))
        def counts(members):
            require(members<=origins.keys(),"cut contains unindexed declarations")
            return dict(Counter(population(origins[n],classes) for n in members))
        for item in union["records"]:
            q=item["record"];receipt=item["receipt"]
            try:
                require(receipt["verdict_sha256"]==digest(q),"cut verdict differs")
                t=roots.get(q["target"])
                # Calibration has no production provenance.
                if t is None:continue
                seeds=receipt["compiler_seeds"];require(set(seeds)==set(EDGES),"missing compiler seed channels")
                members=graph.closure_many({n for xs in seeds.values() for n in xs})
                require(graph.check_closed(members) and digest(sorted(members))==q["closure"]["candidate_membership_sha256"]
                        and len(members)+1==q["closure"]["candidate_count"],"cut closure membership differs")
                require(not any(optional_module(origins[n],p) for n in members),"optional source entered candidate proof")
                c=counts(members);baseline=None;removed=[];added=[]
                if t.get("kind","type")=="type":
                    b=graph.closure(t["root"])-{t["root"]}
                    require(graph.check_closed(b|{t["root"]}) and len(b)+1==q["closure"]["baseline_count"],"cut baseline differs")
                    removed=sorted(b-members);added=sorted(members-b)
                    require(removed==receipt["closure"]["removed"] and added==receipt["closure"]["added"],"cut delta differs")
                    baseline=counts(b)
                arithmetic=c.get("A_ATTRIBUTED_COMPACT",0)
                results.append({"target":q["target"],"candidate":q["candidate"],"status":q["status"],
                    "type_sha256":q["type_expression_sha256"],"proof_sha256":q["proof_expression_sha256"],
                    "origins":item["origins"],"baseline_populations":baseline,"candidate_populations":c,
                    "expanded_candidate_count":q["closure"]["expanded_candidate_count"],
                    "arithmetic_delta":None if baseline is None else arithmetic-baseline.get("A_ATTRIBUTED_COMPACT",0),
                    "unresolved_count":sum(v for k,v in c.items() if "UNRESOLVED" in k or "OVERLAY_OR_ABSENT" in k),
                    "removed_count":len(removed),"removed_sha256":digest(removed),"added_count":len(added),"added_sha256":digest(added),
                    "first_attributed_edges":crossing(graph,seeds,origins),
                    "membership_sha256":q["closure"]["candidate_membership_sha256"],
                    "authority":"EXACT_QUALIFIED_CUT_NOT_MATHEMATICAL_NECESSITY"})
            except (ValueError,KeyError,TypeError,OSError) as exc:errors.append({"target":q["target"],"candidate":q["candidate"],"reason":str(exc)[:1200]})
    finally:graph.db.close()
    groups={}
    for r in results:groups.setdefault(r["target"],[]).append(r)
    frontier={k:[{"candidate":r["candidate"],"arithmetic":r["candidate_populations"].get("A_ATTRIBUTED_COMPACT",0),
                   "expanded":r["expanded_candidate_count"],"unresolved":r["unresolved_count"]} for r in pareto(v)]
              for k,v in sorted(groups.items())}
    write(out/"ARITHMETIC_CUT_FRONTIER.json",{"schema":"OPICA_R10_ARITHMETIC_CUT_FRONTIER_V1","epoch":epoch,
        "baseline":provenance["baseline"],"records":results,"pareto_by_exact_target":frontier,"errors":errors,
        "scope":"QUALIFIED_OBSERVED_PROOFS_ONLY; NO_GLOBAL_MINIMALITY; NO_PREIMPORT_PROOF_IDENTITY",
        "RH":"OPEN"})
    return {"records":len(results),"errors":errors}
