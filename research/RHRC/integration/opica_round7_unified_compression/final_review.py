"""Independent reviewed release transaction. A PASS here is not RH admission."""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import re
import subprocess
from .common import HERE,REPO,identity,load,require,sha,digest,write,safe_output
from .transport import verify
from .durable_archive import readback
from .legacy_harvest import job_key

CLASSES={"FORMAL_VALIDITY","REGRESSION","RESEARCH_PRODUCING","INFRASTRUCTURE","OPTIONAL_HISTORICAL"}
SECTIONS=("formal_truth","workflow_harvest","what_changed","upstream_implications","downstream_implications",
          "resurrected_routes","RH_relevant_hypotheses","falsification_checks","next_moves")
CHECKS=("boundary_and_degenerate_cases","normalization_and_scaling","quantifier_order","hidden_RH_equivalent_premises",
        "circularity","matched_countermodels","same_source_identity")
REVIEW_GATES={"FALSIFICATION","DURABLE_PRODUCTS","POST_GREEN_HARVEST"}

def packet(morning,harvest,publication,readback_path):
    verify(morning);verify(harvest);r=load(morning/"ROUND7_ACCEPTANCE.json")
    epoch=r["epoch"];ident={k:epoch[k] for k in ("head","tree")}
    pub=load(publication);back=load(readback_path);h=load(harvest/"LEGACY_WORKFLOW_HARVEST.json")
    require(pub["epoch"]==back["epoch"]==epoch and back["publication_sha256"]==sha(publication)
            and h["identity"]==ident and pub["morning_manifest_sha256"]==sha(morning/"TRANSPORT_MANIFEST.json")
            and pub["final_harvest_manifest_sha256"]==sha(harvest/"TRANSPORT_MANIFEST.json"),"review inputs differ")
    cases=load(morning/"FINAL_REVIEW_REQUIREMENTS.json")
    require(cases["epoch"]==epoch,"falsification requirements epoch differs")
    controls=load(HERE/"historical_regressions.json")["entries"]
    routes=load(HERE/"HISTORICAL_REOPENING.json")["routes"]
    qualified=load(morning/"QUALIFIED_COMPOSITIONS.json")["records"]
    candidates=[{"target":x["target"],"candidate":x["candidate"],"receipt_sha256":digest(x)} for x in qualified]
    require(len({(x["target"],x["candidate"]) for x in candidates})==len(candidates),"duplicate reviewed candidate")
    jobs=h["actual_job_logs"]
    require(len({job_key(j) for j in jobs})==len(jobs)==h["job_denominator"],"workflow review denominator differs")
    return {"schema":"OPICA_R10_FINAL_REVIEW_PACKET_V1","epoch":epoch,
        "morning_manifest_sha256":sha(morning/"TRANSPORT_MANIFEST.json"),
        "execution_acceptance_sha256":sha(morning/"ROUND7_ACCEPTANCE.json"),
        "requirements_sha256":sha(morning/"FINAL_REVIEW_REQUIREMENTS.json"),
        "final_harvest_sha256":sha(harvest/"LEGACY_WORKFLOW_HARVEST.json"),
        "publication_sha256":sha(publication),"readback_sha256":sha(readback_path),
        "jobs":[{"key":list(job_key(j)),"classification":j["classification"],"job_status":j["job_status"],
                 "conclusion":j["conclusion"],"collection_status":j["status"],"log_sha256":j.get("sha256"),
                 "workflow_path":j.get("workflow_path"),"job_name":j["job_name"]} for j in jobs],
        "controls":controls,"routes":routes,"candidates":candidates,"candidate_checks":list(CHECKS),
        "post_green_sections":list(SECTIONS),"RH":"OPEN","C1":"OPEN","Step4":"OPEN"}

def prepare(morning,harvest,publication,readback_path,out):
    out=safe_output(out);p=packet(morning,harvest,publication,readback_path)
    write(out/"FINAL_REVIEW_PACKET.json",p)
    def pending(**k):return {**k,"disposition":"PENDING","analysis":"","evidence":[]}
    review={"schema":"OPICA_R10_SIGNED_REVIEW_V1","packet_sha256":sha(out/"FINAL_REVIEW_PACKET.json"),
        "decision":"PENDING","reviewer_fingerprint":"","RH":"OPEN","C1":"OPEN","Step4":"OPEN",
        "jobs":[pending(key=j["key"],classification=j["classification"],previous_comparison="") for j in p["jobs"]],
        "controls":[pending(id=c["id"]) for c in p["controls"]],
        "routes":[pending(id=r["id"],changed_premise="",original_obstruction="") for r in p["routes"]],
        "candidates":[{"target":c["target"],"candidate":c["candidate"],"receipt_sha256":c["receipt_sha256"],
                       "checks":{k:pending() for k in CHECKS}} for c in p["candidates"]],
        "post_green":{s:pending() for s in SECTIONS},
        "publication":{"store_id":load(publication)["store_id"],"retention_policy":"",
                       "retrieval_verified":False,"independent_review":False}}
    write(out/"REVIEW_TEMPLATE.json",review)

def signed_review(review,signature,trust,trust_sha256):
    require(sha(trust)==trust_sha256,"operator review trust policy differs")
    t=load(trust)
    require(t["schema"]=="OPICA_R10_REVIEW_TRUST_V1" and t["reviewer_fingerprints"],"no independent reviewer configured")
    allowed={x.upper() for x in t["reviewer_fingerprints"]}
    producers={x.upper() for x in t["producer_fingerprints"]}
    require(all(re.fullmatch(r"[0-9A-F]{40,64}",x) for x in allowed|producers)
            and producers and not allowed&producers,"reviewer/producer trust separation absent")
    # Use the operator's separately managed GPG keyring. No repository key is trusted
    # by its presence in a candidate artifact.
    r=subprocess.run(["gpg","--batch","--no-auto-key-retrieve","--status-fd","1","--verify",str(signature),str(review)],
                    capture_output=True,text=True,timeout=90,check=True)
    valid=[x.split() for x in r.stdout.splitlines() if x.startswith("[GNUPG:] VALIDSIG ")]
    require(len(valid)==1,"independent review signature missing or ambiguous")
    fingerprints={valid[0][2].upper(),valid[0][-1].upper()}
    row=load(review);signer=row["reviewer_fingerprint"].upper()
    require(signer in allowed&fingerprints and not signer in producers,"review signature not authorized")
    return row,signer

def evidence_index(publication):
    result={}
    for obj in publication["objects"]:
        key=obj["sha256"]
        if key in result:require(result[key]==obj["members"],"content-addressed inventory conflict")
        result[key]=obj["members"]
    return result

def validate_evidence(row,index,allowed):
    require(row["disposition"] in allowed and isinstance(row["analysis"],str) and len(row["analysis"].strip())>=12,
            "review analysis or disposition incomplete")
    require(isinstance(row["evidence"],list) and row["evidence"],"review evidence missing")
    for e in row["evidence"]:
        require(set(e)=={"object_sha256","member","sha256"} and e["object_sha256"] in index
                and e["member"] in index[e["object_sha256"]]
                and index[e["object_sha256"]][e["member"]]["sha256"]==e["sha256"],
                "review reference not bound to retained bytes")

def exact_map(rows,key):
    result={key(r):r for r in rows};require(len(result)==len(rows),"duplicate reviewed item");return result

def check_review(review,p,publication):
    require(review["schema"]=="OPICA_R10_SIGNED_REVIEW_V1" and review["decision"]=="ACCEPT_RESEARCH_SCOPE"
            and review["RH"]==review["C1"]==review["Step4"]=="OPEN","review cannot admit terminal claim")
    idx=evidence_index(publication)
    jobs=exact_map(review["jobs"],lambda r:tuple(r["key"]))
    wanted=exact_map(p["jobs"],lambda r:tuple(r["key"]))
    require(jobs.keys()==wanted.keys(),"reviewed workflow denominator differs")
    for k,j in wanted.items():
        d=jobs[k]
        require(d["classification"] in CLASSES and isinstance(d["previous_comparison"],str)
                and len(d["previous_comparison"].strip())>=8,"workflow classification/comparison missing")
        if j["classification"]=="OPTIONAL_HISTORICAL":
            require(d["classification"]=="OPTIONAL_HISTORICAL","optional historical scope changed")
        else:require(d["classification"]!="OPTIONAL_HISTORICAL","mandatory job silently waived")
        if j["collection_status"]=="CAPTURED":
            validate_evidence(d,idx,{"REVIEWED_EXACT_RESULT","REVIEWED_OPTIONAL_RESULT"})
            require(any(e["sha256"]==j["log_sha256"] for e in d["evidence"]),"job review missing actual log")
            if d["classification"]!="OPTIONAL_HISTORICAL" and j["conclusion"]!="success":
                # Preserve the failed attempt. A later exact-head same-run job
                # can resolve it only when its successful log is also reviewed.
                later=[x for x in wanted.values() if x["key"][0]==j["key"][0]
                       and x["key"][1]>j["key"][1] and x["job_name"]==j["job_name"]
                       and x["workflow_path"]==j["workflow_path"] and x["conclusion"]=="success"
                       and x["collection_status"]=="CAPTURED"]
                require(any(e["sha256"]==x["log_sha256"] for x in later for e in d["evidence"]),
                        "mandatory failed attempt has no reviewed later exact-job success")
        elif j["collection_status"]=="SKIPPED_EXPLICIT_NOT_PASS":
            validate_evidence(d,idx,{"NOT_APPLICABLE_EXACT_EVENT"})
        elif d["classification"]=="OPTIONAL_HISTORICAL":
            validate_evidence(d,idx,{"OPTIONAL_NOT_EXECUTED_OR_UNAVAILABLE"})
        else:raise ValueError("mandatory job evidence incomplete")
    controls=exact_map(review["controls"],lambda r:r["id"])
    require(controls.keys()=={r["id"] for r in p["controls"]},"historical control denominator differs")
    for d in controls.values():
        validate_evidence(d,idx,{"PRESERVED","FALSIFIED_IN_EXACT_SCOPE","SUPERSEDED_BY_QUALIFIED_PROOF"})
    routes=exact_map(review["routes"],lambda r:r["id"])
    require(routes.keys()=={r["id"] for r in p["routes"]},"historical route denominator differs")
    for d in routes.values():
        require(len(d["changed_premise"].strip())>=8 and len(d["original_obstruction"].strip())>=8,"historical obstruction comparison missing")
        validate_evidence(d,idx,{"STILL_BLOCKED","WEAKENED","WORTH_RERUNNING","QUALIFIED_EXACT_TARGET_ONLY","SUPERSEDED","FALSIFIED"})
    candidates=exact_map(review["candidates"],lambda r:(r["target"],r["candidate"]))
    wanted=exact_map(p["candidates"],lambda r:(r["target"],r["candidate"]))
    require(candidates.keys()==wanted.keys(),"candidate review denominator differs")
    for k,c in candidates.items():
        require(c["receipt_sha256"]==wanted[k]["receipt_sha256"] and set(c["checks"])==set(CHECKS),"candidate/check identity differs")
        for d in c["checks"].values():
            validate_evidence(d,idx,{"SURVIVES_EXACT_SCOPE","FALSIFIED_IN_EXACT_SCOPE","NOT_APPLICABLE_EXPLAINED"})
    require(set(review["post_green"])==set(SECTIONS),"post-green review denominator differs")
    for d in review["post_green"].values():validate_evidence(d,idx,{"REVIEWED"})
    pub=review["publication"]
    require(pub["store_id"]==publication["store_id"] and pub["retrieval_verified"] is True
            and pub["independent_review"] is True and len(pub["retention_policy"].strip())>=20,
            "durable retention review missing")
    return True

def complete(morning,harvest,publication,readback_path,store,packet_path,review,signature,trust,trust_sha256,out):
    out=safe_output(out);ident=identity()
    statuses={};reason=None;signer=None
    try:
        p=packet(morning,harvest,publication,readback_path)
        require(load(packet_path)==p,"final review packet differs from actual evidence")
        require({k:p["epoch"][k] for k in ident}==ident,"final review checkout differs")
        from ..documentation_combined.merge_all_scope import validate_descendant
        scope=validate_descendant(require_clean=True)
        require(scope["checked_commit"]==ident["head"] and scope["checked_tree"]==ident["tree"],"final source scope differs")
        a=load(morning/"ROUND7_ACCEPTANCE.json");statuses=dict(a["gates"])
        require(set(statuses)==set(load(HERE/"ACCEPTANCE.json")["required"]),"release gate denominator differs")
        pub=load(publication);back=load(readback_path)
        require(readback(publication,store,pub["store_id"])==back and pub["complete"]
                and back["status"]=="PASS_ALL_RETAINED_BYTES","complete independent archival readback absent")
        h=load(harvest/"LEGACY_WORKFLOW_HARVEST.json")
        require(h["collection_complete"] and not h["errors"],"complete final workflow harvest absent")
        signed,signer=signed_review(review,signature,trust,trust_sha256)
        require(signed["packet_sha256"]==sha(packet_path),"review signature is for a different packet")
        check_review(signed,p,pub)
        for k in REVIEW_GATES:
            statuses[k]={"status":"PASS","authority":"INDEPENDENT_SIGNED_EXACT_EVIDENCE_REVIEW",
                         "review_sha256":sha(review),"reviewer":signer}
        # Never turn an incomplete execution, epoch, or canonical gate into a
        # reviewed PASS. The exact prelaunch-generated tree is still required.
        from .harvest import bounded_gate
        bounded_gate(morning)
        require(not load(morning/"ARITHMETIC_CUT_FRONTIER.json")["errors"],"arithmetic-cut reconciliation incomplete")
    except (ValueError,OSError,KeyError,TypeError,subprocess.SubprocessError) as exc:reason=str(exc)[:2000]
    accepted=reason is None and bool(statuses) and all(v["status"]=="PASS" for v in statuses.values())
    write(out/"FINAL_COMPLETION.json",{"schema":"OPICA_R10_FINAL_COMPLETION_V1",**ident,
          "accepted_research_scope":accepted,"status":"PASS_REVIEWED_RESEARCH_SCOPE_ONLY" if accepted else "OPEN",
          "gates":statuses,"reason":reason,"reviewer":signer,"RH":"OPEN","C1":"OPEN","Step4":"OPEN",
          "manual_mathematical_admission":"SEPARATE","automatic_merge":False})
    require(accepted,"reviewed release gate remains open")

if __name__=="__main__":
    a=argparse.ArgumentParser();sub=a.add_subparsers(dest="mode",required=True)
    b=sub.add_parser("prepare")
    for n in ("morning","harvest","publication","readback","out"):b.add_argument(n,type=Path)
    c=sub.add_parser("complete")
    for n in ("morning","harvest","publication","readback","store","packet","review","signature","trust","out"):c.add_argument(n,type=Path)
    c.add_argument("--trust-sha256",required=True)
    x=a.parse_args()
    if x.mode=="prepare":prepare(x.morning,x.harvest,x.publication,x.readback,x.out)
    else:complete(x.morning,x.harvest,x.publication,x.readback,x.store,x.packet,x.review,x.signature,x.trust,x.trust_sha256,x.out)
