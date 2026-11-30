"""Bind real exact proof and historical-control evidence to the review denominator.

Automatic compiler controls establish only their exact statement, axiom and
closure scope. Historical falsifiers and candidate-specific mathematical
experiments still require actual independently reviewed results.
"""
from .common import HERE, load, require, sha, digest, write
from .transport import verify

PATTERNS={
    "R2_ENDPOINTS":("round2","round 2"),"R4_TRANSPORT":("round4","round 4"),
    "DISK_LIMITS":("round7","round 7"),"RUNTIME_ABI":("round4","round 4"),
    "PUBLIC_TYPES":("native","direct"),"NATIVE_FIXTURES":("native","target-preflight"),
    "CANONICAL":("documentation","canonical"),"UFE":("round4","round 4"),
    "EMPTY_PREDECESSOR":("round4","round 4"),"P202":("post-202","post202"),
    "P214":("post-214","post214"),"K3":("post287","wp4"),
    "ROUND6":("round 6","round6"),
}

def build(out,epoch,legacy):
    union=load(out/"QUALIFIED_PROOF_UNION.json");require(union["epoch"]==epoch,"scientific control source differs")
    candidates=[]
    for item in union["records"]:
        q=item["record"];r=item["receipt"]
        require(r["verdict_sha256"]==digest(q) and q["alternate_kernel"]=="PASS"
                and q["fresh_stock_identity"]=="PASS_EXACT","scientific proof receipt not qualified")
        candidates.append({"target":q["target"],"candidate":q["candidate"],"receipt_sha256":digest(q),
            "proof_expression_sha256":q["proof_expression_sha256"],"type_expression_sha256":q["type_expression_sha256"],
            "compiler_closure_sha256":q["closure"]["candidate_membership_sha256"],
            "compiler_control":"EXACT_TYPE_STANDARD_AXIOMS_AND_COMPLETE_FORBIDDEN_CLOSURE_CHECKED",
            "alternate_log_sha256":r["comparator_log_sha256"],
            "mathematical_controls":"REQUIRES_INDEPENDENT_BOUNDARY_CIRCULARITY_AND_COUNTERMODEL_REVIEW"})
    jobs=[];errors=[]
    if legacy and (legacy/"LEGACY_WORKFLOW_HARVEST.json").is_file():
        try:
            verify(legacy);h=load(legacy/"LEGACY_WORKFLOW_HARVEST.json")
            require(h["identity"]=={k:epoch[k] for k in ("head","tree")},"historical control harvest differs")
            for j in h["actual_job_logs"]:
                if j["status"]!="CAPTURED":continue
                require(sha(legacy/j["file"])==j["sha256"],"historical control log bytes differ")
                jobs.append(j)
        except (ValueError,OSError,KeyError,TypeError) as exc:errors.append(str(exc)[:1200])
    controls=[]
    for c in load(HERE/"historical_regressions.json")["entries"]:
        patterns=PATTERNS.get(c["id"],())
        linked=[{"run":j["run"],"attempt":j["attempt"],"job":j["job"],"sha256":j["sha256"],"conclusion":j["conclusion"]}
                for j in jobs if any(p in (j["workflow"]+" "+j["job_name"]+" "+str(j["workflow_path"])).lower() for p in patterns)]
        controls.append({**c,"candidate_replay_evidence":linked,
                         "status":"REQUIRES_EXACT_CONTROL_INTERPRETATION" if linked else "REPLAY_EVIDENCE_NOT_YET_RECEIVED"})
    by={c["id"]:c for c in controls}
    routes=[]
    for r in load(HERE/"HISTORICAL_REOPENING.json")["routes"]:
        routes.append({**r,"qualified_exact_candidates":[c for c in candidates if c["target"] in r["targets"]],
                       "control_evidence":by[r["control"]]["candidate_replay_evidence"],
                       "route_status":"OPEN_REQUIRES_MATCHED_COUNTERMODEL_REVIEW"})
    write(out/"SCIENTIFIC_CONTROL_EVIDENCE.json",{"schema":"OPICA_R10_SCIENTIFIC_CONTROLS_V1","epoch":epoch,
        "controls":controls,"candidates":candidates,"routes":routes,"errors":errors,
        "authority":"ACTUAL_COMPILER_AND_LOG_EVIDENCE_NOT_SCIENTIFIC_REVIEW_VERDICT","RH":"OPEN"})
