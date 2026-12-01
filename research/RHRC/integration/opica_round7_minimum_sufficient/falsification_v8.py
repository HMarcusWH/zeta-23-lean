"""Separate finite fixture replay, candidate identity and historical applicability."""
from .policy import OPEN,historical_leads,read
from .falsification_v5 import controls
from ..opica_round7_unified_compression.common import require,digest

def ledger(proofs,execution,mapping):
    a=controls();b=controls()
    require(a==b,"exact finite controls did not replay")
    by={r["id"]:r for r in a};wanted={x["control"] for x in historical_leads()}|{c for t in read("INTERFACE_TEMPLATES.json")["templates"] for c in t["controls"]}
    source_by={}
    for s in (mapping or {}).get("records",[]):
        source_by.setdefault(s["lead"],[]).append(s)
    rec=[]
    for control in sorted(wanted|set(by)):
        leads=[x for x in historical_leads() if x["control"]==control]
        tids={x["target"] for x in leads}
        for t in read("INTERFACE_TEMPLATES.json")["templates"]:
            if control in t["controls"]:tids.update(t["targets"])
        bound=[{"target":p["target"],"type_sha256":p["type_sha256"],"proof_sha256":p["proof_sha256"],"receipt_sha256":p["receipt_sha256"],
                "status":"REQUIRES_EXACT_COUNTERMODEL_APPLICABILITY_REVIEW"} for p in proofs if p["target"] in tids]
        matches=[e for e in execution if e["target"] in tids]
        locators=[l for x in leads for l in source_by.get(x["id"],[])]
        rec.append({"id":control,"targets":sorted(tids-{None}),"finite_fixture":by.get(control),
                    "fixture_sha256":digest(by[control]) if control in by else None,"fixture_replayed":control in by,
                    "source_locators":locators,"candidate_bindings":bound,"source_execution":matches,
                    "status":"FINITE_REPLAY_ONLY_HISTORICAL_APPLICABILITY_OPEN" if control in by else "OPEN_EXACT_HISTORICAL_CONTROL_REQUIRED"})
    return {"schema":"OPICA_MSM_FALSIFICATION_LEDGER_V8","records":rec,"finite_replay_sha256":digest(a),
            "full_source_matched_control_acceptance":False,"authority":"FINITE_REGRESSION_AND_CANDIDATE_CROSSWALK_NOT_UNIVERSAL_FALSIFICATION","claims":OPEN}
