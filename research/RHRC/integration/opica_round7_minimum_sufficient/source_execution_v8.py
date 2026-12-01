"""Reconcile reviewed historical obligations with actual independently checked search results."""
from __future__ import annotations
from .policy import OPEN,read,historical_leads
from ..opica_round7_unified_compression.common import require,digest,load,sha
from .dispositions_v2 import complete_search

def contract(plan):
    f=plan["frozen"];t=f["target"]
    require(plan["freeze_sha256"]==digest(f),"source execution freeze differs")
    return {"target":plan["id"],"type_sha256":t["expected_type_hash"],
            "type_expression_sha256":digest(f["expected_expression"]),
            "target_policy_sha256":digest(f["target_policy"]),
            "supplier_scope_sha256":digest({"constants":sorted(t["allowed_constants"].values()),"imports":t["imports"],
                "denials":t["forbidden_constants"],"axioms":t["allowed_axioms"],"budget":f["budget"],
                "prerequisites":f.get("prerequisite_receipts",{})}),
            "freeze_sha256":plan["freeze_sha256"]}
def ordinary_rows(lanes,rows):
    result=[]
    for name,(folder,report) in sorted(lanes.items()):
        for r in report["records"]:
            tid=r["id"]
            if tid not in rows or rows[tid]!=r:continue
            work=folder/"targets"/tid;path=work/"FROZEN_PLAN.json"
            if not path.is_file() or load(path).get("status")!="FROZEN":continue
            p=load(path)
            result.append({**contract(p),"population":"MSM","complete":complete_search(r),"qualified":r["status"]=="QUALIFIED_EXACT_PROPOSITION",
                "disposition":r.get("execution_disposition",r["status"]),"result_sha256":digest(r),
                "artifact_sha256":sha(work/"TRANSPORT_MANIFEST.json"),"claims":OPEN})
    return result
def base_rows(plans,actual,qualified,disposition):
    result=[]
    for p in plans:
        tid=p["id"]
        if "frozen" not in p or tid not in actual:continue
        row=actual[tid];d=disposition({tid}, {tid:row},qualified)
        result.append({**contract(p),"population":"ROUND7","complete":d["disposition"]=="COMPLETE_BOUNDED_EXECUTION",
             "qualified":any(q["target"]==tid for q in qualified),
             "disposition":d["disposition"],"result_sha256":digest(row),"claims":OPEN})
    return result

def reconcile(mapping,contacts,historical,execution):
    # A locator is source evidence. A review of exact assumptions and supplier
    # scope is separately required; similarity and a new target ID never suffice.
    by={}
    for e in execution:
        require(e["target"] not in by,"ambiguous source execution target");by[e["target"]]=e
    sources=mapping["records"];manifest=mapping["manifest_sha256"]
    require(all(x["corpus_manifest_sha256"]==manifest for x in (contacts,historical)),"historical contact corpus differs")
    leads={x["id"]:x for x in historical_leads()}
    actual={x["id"]:x for x in historical["records"]}
    require(len(actual)==len(historical["records"]) and set(actual)==set(leads),"historical lead denominator differs")
    templates={(t["template_id"],tid):t for t in read("INTERFACE_TEMPLATES.json")["templates"] for tid in t["targets"]}
    cr={(x["template"],x["target"]):x for x in contacts["records"]}
    require(len(cr)==len(contacts["records"]) and set(cr)==set(templates),"requirement contact denominator differs")
    fields=("type_sha256","type_expression_sha256","target_policy_sha256","supplier_scope_sha256")
    def reviewed(locator,e,kind,key,role=None):
        q=locator.get("execution_review")
        if not isinstance(q,dict):return False
        return (q.get("schema")=="OPICA_MSM_REVIEWED_SOURCE_EXECUTION_V1" and q.get("relation")=="EXACT_HISTORICAL_OBLIGATION"
            and q.get("kind")==kind and q.get("key")==key and q.get("role")==role
            and q.get("target")==e["target"] and all(q.get(k)==e[k] for k in fields)
            and q.get("source_excerpt_sha256")==locator["excerpt_sha256"]
            and isinstance(q.get("assumption_scope_review"),str) and bool(q["assumption_scope_review"].strip()))
    rec=[]
    for k,spec in leads.items():
        row=actual[k];e=by.get(spec["target"]);loc=[x for x in sources if x["lead"]==k]
        require(row["source_locators"]==loc,"historical source locator inventory differs")
        ok=bool(e and e["complete"] and e["type_sha256"]==row["target_type_sha256"] and any(reviewed(x,e,"lead",k) for x in loc))
        rec.append({"id":k,"target":spec["target"],"mandatory":spec["mandatory"],"status":"RECONCILED_EXACT_BOUNDED_SEARCH" if ok else "OPEN_SOURCE_OR_EXECUTION_MATCH",
                    "source_locators_sha256":digest(loc),"execution":e})
    req=[]
    for (name,tid),spec in sorted(templates.items()):
        c=cr[(name,tid)];e=by.get(tid);roles=[]
        for role in spec["prerequisite_proofs"]:
            # All roles require an explicit separately frozen execution binding;
            # one matching theorem must not silently discharge a different obligation.
            matched=[]
            for l in sources:
                q=l.get("execution_review") or {};candidate=by.get(q.get("target"))
                a=l["anchor"]
                if not any(a==x or a.startswith(x) and x in {"H18","H20","H21","H22"} for x in spec["anchors"]):continue
                if candidate and candidate["complete"] and candidate["qualified"] and reviewed(l,candidate,"template",name+":"+tid,role):matched.append(candidate["target"])
            roles.append({"role":role,"targets":sorted(set(matched))})
        ok=bool(e and e["complete"] and e["type_sha256"]==c["type_sha256"] and all(r["targets"] for r in roles))
        req.append({"template":name,"target":tid,"roles":roles,"status":"RECONCILED_EXACT_BOUNDED_SEARCH" if ok else "OPEN_SOURCE_OR_EXECUTION_MATCH"})
    return {"schema":"OPICA_MSM_SOURCE_EXECUTION_RECONCILIATION_V1","corpus_manifest_sha256":manifest,
         "historical":rec,"requirements":req,"historical_complete":all(x["status"]=="RECONCILED_EXACT_BOUNDED_SEARCH" for x in rec if x["mandatory"]),
         "requirements_complete":all(x["status"]=="RECONCILED_EXACT_BOUNDED_SEARCH" for x in req),
         "authority":"REVIEWED_SOURCE_BOUND_BOUNDED_EXECUTION_ONLY_NOT_HISTORICAL_THEOREM_DISCHARGE","claims":OPEN}
