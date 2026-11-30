"""Exact local population and mandatory closure audit. Never import the original tree."""
from .common import HERE, load, require, digest, local

def policy():
    p=load(HERE/"MANDATORY_SCOPE.json")
    require(p["schema"]=="OPICA_R10_MANDATORY_SCOPE_V1" and p["RH"]=="OPEN","scope policy differs")
    return p

def optional_module(name,p=None):
    p=policy() if p is None else p
    return name in p["excluded_modules"] or any(name.startswith(x) or name==x.rstrip(".") for x in p["external_module_prefixes"])

def validate_inventory(inventory):
    p=policy()
    expected=set(p["excluded_modules"])
    excluded={m for m,r in inventory.items() if r["disposition"]=="EXCLUDED_SEPARATE_EPOCH"}
    absent={m for m,r in inventory.items() if r["effective_sha256"] is None}
    require(excluded==expected and absent==expected,"mandatory staging exclusion inventory differs: "+repr(sorted(absent^expected)))
    require({m for m in inventory if m.startswith("Zeta23WindowArithmetic.")}=={m for m in expected if m.startswith("Zeta23WindowArithmetic.")},
            "optional original adapter inventory changed")
    require(all(r["disposition"] in {"EXACT","COMPATIBILITY_OVERLAY","EXCLUDED_SEPARATE_EPOCH"} for r in inventory.values()),
            "unexpected mandatory source disposition")
    return sorted(expected)

def audit(graph,epoch,scope,inventory=None):
    """Audit the original-external exclusion over compiler type/value/structural closure."""
    p=policy()
    if inventory is not None:validate_inventory(inventory)
    if scope!="full":
        return {"schema":"OPICA_R10_SCOPE_AUDIT_V1","epoch":epoch,"scope":scope,
                "status":"SCOPED_NOT_FULL_ROOT_AUDIT","policy_sha256":digest(p),"RH":"OPEN"}
    blocked={n for n,m in graph.db.execute("SELECT name,module FROM node") if optional_module(m,p)}
    roots=[]
    for r in load(HERE/"ROOTS.json")["roots"]:
        roots.append((r["id"],r["declaration"],"type"))
    for r in load(HERE/"TARGETS.json")["targets"]:
        roots.append(("target:"+r["id"],r["root"],r.get("kind","type")))
    results=[]
    for label,name,kind in roots:
        statement=graph.target_statement(name,kind)
        if statement is None and (kind=="value" or graph.origin(name) is None):
            results.append({"id":label,"declaration":name,"status":"MISSING_ROOT"});continue
        seeds=statement["type_constants"] if kind=="value" else [name]
        try:members=graph.closure_many(seeds)
        except (ValueError,KeyError) as exc:
            results.append({"id":label,"declaration":name,"status":"BLOCKED","reason":str(exc)[:1000]});continue
        hits=sorted(members&blocked)
        complete=graph.check_closed(members)
        results.append({"id":label,"declaration":name,"kind":kind,"members":len(members),
                        "membership_sha256":digest(sorted(members)),"excluded_dependencies":hits,
                        "status":"PASS" if complete and not hits else "BLOCKED"})
    complete=not blocked and all(r["status"]=="PASS" for r in results)
    return {"schema":"OPICA_R10_SCOPE_AUDIT_V1","epoch":epoch,"scope":scope,
            "status":"PASS_MANDATORY_ROOTS_WITHOUT_EXTERNAL_ORIGINAL" if complete else "BLOCKED",
            "policy_sha256":digest(p),"excluded_modules":p["excluded_modules"],
            "observed_optional_declarations":sorted(blocked),"roots":results,
            "original_direct":"OPTIONAL_NOT_EXECUTED_NOT_PASSED","RH":"OPEN"}
