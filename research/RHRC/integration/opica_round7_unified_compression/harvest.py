"""Morning handover and fail-closed campaign acceptance from actual receipts."""
from __future__ import annotations
import argparse
import os
from collections import Counter
from pathlib import Path
from .common import HERE,REPO,identity,load,require,safe_output,sha,write
from .transport import verify,seal,verify_first_generation
from .journal_adapter import replay
from .dependency_graph import Graph

REQUIRED_UPSTREAM = {"launch","historical-receipts","compiler","historical-host","preimport-host","frontier-compiler","frontier-discovery","frontier-capsules","frontier-search","discovery","target-capsules","governed-search","alternate-kernel","early-alternate","provider-generation"}
STOCK_REPLAY = {"STOCK_REPLAY_NEW_CONDITIONAL","STOCK_REPLAY_COMPRESSED_CANDIDATE","STOCK_REPLAY_NO_COMPRESSION","STOCK_REPLAY_NEW_PROPOSITION","STOCK_REPLAY_ALTERNATIVE_TERMINAL"}
COMPLETE_OUTCOME = STOCK_REPLAY | {"NO_MATCH_IN_GRAMMAR","SCOPED_APPLICATION_REJECTED"}

def execution_disposition(expected,actual,qualified):
    require(set(actual)<=set(expected),"unexpected execution lane")
    qualified_ids={(a["target"],a["candidate"]) for a in qualified}
    outcomes=[]
    for lane,record in actual.items():
        require(all(r["target"]==lane for r in record["outcomes"]),"outcome target does not match lane")
        outcomes.extend(record["outcomes"])
    budget_stops=[r for r in outcomes if r.get("status") in {"RETRIEVAL_BUDGET_EXHAUSTED","FEEDBACK_BUDGET_EXHAUSTED","DEADLINE_OR_ATTEMPT_BUDGET","RESOURCE_EXHAUSTED"}]
    blocked=[r for r in outcomes if r.get("status") not in COMPLETE_OUTCOME]
    pending=[r for r in outcomes if r.get("status") in STOCK_REPLAY and
             (r.get("target"),r.get("candidate")) not in qualified_ids]
    missing=sorted(set(expected)-set(actual))
    empty=sorted(k for k,v in actual.items() if not v["outcomes"])
    complete=not missing and not empty and not blocked and not pending
    return {"disposition":"COMPLETE_BOUNDED_EXECUTION" if complete else "PARTIAL_OR_BLOCKED_EXECUTION",
            "missing_lanes":missing,"empty_lanes":empty,"blocked_outcomes":len(blocked),
            "alternate_unqualified":len(pending),"configured_budget_stops":len(budget_stops),
            "transport_execution_complete":not missing and not empty,
            "scientific_search_complete":not budget_stops and not blocked,
            "qualification_complete":not pending}

def bounded_gate(directory):
    """Require executed bounded research, not full release or RH admission."""
    verify(directory)
    result=load(directory/"CAMPAIGN_ACCEPTANCE.json")
    require(result["schema"]=="OPICA_R7_EXECUTION_DISPOSITION_V1"
            and result["disposition"]=="COMPLETE_BOUNDED_EXECUTION"
            and not result["missing_lanes"] and not result.get("empty_lanes")
            and result["blocked_outcomes"]==0 and result["alternate_unqualified"]==0,
            "bounded execution incomplete; inspect retained morning evidence")
    upstream=load(directory/"UPSTREAM_JOB_STATUS.json")
    require(REQUIRED_UPSTREAM<=set(upstream) and
            all(upstream[k]["result"]=="success" for k in REQUIRED_UPSTREAM),
            "mandatory upstream campaign job not successful")
    require(result["release_acceptance"]=="OPEN" and result["RH"]=="OPEN",
            "bounded gate cannot promote release or RH")
    require({k:result["epoch"][k] for k in ("head","tree")}==identity(),"bounded gate source differs")
    print("PASS_BOUNDED_EXECUTION_ONLY; RELEASE_OPEN; RH_OPEN")

def harvest(products,executions,alternate,out,early=None,legacy=None,general=None,canonical=None,authority=None,
            raw_alternate=None,early_products=None,early_alternate=None):
    out=safe_output(out)
    verify(products)
    epoch=load(products/"EPOCH_MANIFEST.json")
    require({k:epoch[k] for k in ("head","tree")}==identity(),"harvest source differs")
    coverage=load(products/"SOURCE_COVERAGE.json");planned=load(products/"CAMPAIGN_RESULTS.json")
    from .target_freeze import base_targets
    expected={r["id"] for r in base_targets()}
    actual={};outcomes=[];journal_index={};rejected=[];partial=[]
    for folder in sorted(executions.iterdir()) if executions.is_dir() else []:
        if not (folder/"EXECUTION_RESULTS.json").is_file():
            from .journal_adapter import recover_partial
            for lane in sorted(expected):
                if (folder/"RESEARCH_JOURNAL.jsonl").is_file() and folder.name.startswith("round7-execution-"+lane+"-"):
                    partial.append(recover_partial(folder,epoch,lane));break
            continue
        from .journal_adapter import verify_execution
        try:
            record=verify_execution(folder,epoch)
            lane=record["lane"];require(lane in expected and lane not in actual and record["epoch"]==epoch,
                                       "unexpected/mixed execution lane")
        except (ValueError,OSError,KeyError,TypeError) as exc:
            rejected.append({"artifact":folder.name,"status":"REJECTED_EXECUTION_TRANSPORT","reason":str(exc)[:1500]})
            continue
        j=replay(folder/"RESEARCH_JOURNAL.jsonl")
        require(j==record["journal_replay"],"journal receipt drift")
        journal_index[lane]=j;actual[lane]=record
        outcomes.extend(record["outcomes"])
    alternate_rows=[]
    if (alternate/"ALTERNATE_RESULTS.json").is_file():
        try:
            verify_first_generation(alternate);alt=load(alternate/"ALTERNATE_RESULTS.json")
            require(alt["epoch"]==epoch,"alternate harvest epoch differs")
            alternate_rows=alt["results"];rejected.extend(alt.get("rejected_executions",[]))
        except (ValueError,OSError,KeyError,TypeError) as exc:
            rejected.append({"artifact":alternate.name,"status":"REJECTED_ALTERNATE_TRANSPORT","reason":str(exc)[:1500]})
    by_candidate={(r.get("target"),r.get("candidate")):r for r in outcomes if r.get("candidate")}
    qualified=[];seen_alternate=set()
    for row in alternate_rows:
        try:
            k=(row["target"],row["candidate"]);base=by_candidate.get(k)
            require(k not in seen_alternate,"duplicate alternate candidate");seen_alternate.add(k)
            require(base is not None and row["closure"]==base["closure"] and row["freeze_sha256"]==base["freeze_sha256"]
                    and row["plan"]==base["plan"] and base["status"] in STOCK_REPLAY
                    and all(row.get(k)==base.get(k) for k in ("compiler_result_sha256",
                        "proof_expression_sha256","type_expression_sha256")),
                    "alternate receipt does not bind actual replay")
            if row.get("alternate_kernel")=="PASS":require(row.get("fresh_stock_identity")=="PASS_EXACT","missing fresh alternate proof identity")
        except (ValueError,KeyError,TypeError) as exc:
            rejected.append({"target":row.get("target"),"candidate":row.get("candidate"),"reason":str(exc)[:1000]});continue
        if row.get("alternate_kernel")=="PASS" and row.get("status") in {"PROVED_COMPRESSED","PROVED_NO_COMPRESSION","PROVED_NEW_CONDITIONAL","PROVED_NEW_PROPOSITION","PROVED_ALTERNATIVE_TERMINAL_CANDIDATE"}:
            qualified.append(row)
    from .qualification_audit import reconcile,groups,combine,key
    primary_audit=reconcile(products,executions,groups(raw_alternate or alternate),specialized=True)
    write(out/"PRIMARY_QUALIFICATION_AUDIT.json",primary_audit)
    accepted={key(v["record"]):v["record"] for v in primary_audit["records"]}
    if {key(q):q for q in qualified}!=accepted:
        rejected.append({"stage":"primary-qualification","reason":"merged results differ from raw independent receipts"})
    qualified=[accepted[k] for k in sorted(accepted)]
    rejected.extend(primary_audit["errors"])
    early_audit={"records":[],"dispositions":[],"errors":[],"complete":epoch.get("scope")=="PRODUCTION_CANARY_ONLY","RH":"OPEN"}
    if early_products is not None:
        try:
            early_audit=reconcile(early_products,early,groups(early_alternate),products)
        except (ValueError,OSError,KeyError,TypeError) as exc:
            early_audit["errors"].append({"reason":str(exc)[:1200]})
    write(out/"EARLY_QUALIFICATION.json",early_audit)
    union=combine(primary_audit,early_audit)
    write(out/"QUALIFIED_PROOF_UNION.json",{"epoch":epoch,"records":union,"RH":"OPEN",
          "authority":"DEDUPLICATED_EXACT_PROOF_IDENTITIES"})
    write(out/"RECURSIVE_ASSURANCE.json",{"epoch":epoch,"specialized":primary_audit["specialized"],
          "raw_receipt_errors":primary_audit["errors"],"RH":"OPEN"})
    hist=load(products/"ROUND7_STATUS.json")["historical_receipts"]
    gates={"SOURCE_SCOPE":"REQUIRES_FINAL_SOURCE_RECEIPT",
           "HISTORICAL_RECEIPTS":"PASS" if hist.get("complete") else "OPEN",
           "EPOCH_COVERAGE":"OPEN" if coverage.get("absent_modules") else "REQUIRES_EXTERNAL_EPOCH_DISPOSITION",
           "COMPILER_GRAPH":"PASS" if coverage.get("complete_graph") else "OPEN",
           "TYPE_ATLAS":"PASS" if coverage.get("complete_graph") and coverage.get("proposition_export_complete") else "OPEN",
           "FFBBP_CONTACTS":"EXECUTED_DISCOVERY_ONLY",
           "OOL_FRONTIER":"EXECUTED_DISCOVERY_ONLY",
           "SHARED_CORE":"PASS" if all(r["status"]=="COMPLETE_GRAPH_CLOSURE" for r in load(products/"SHARED_CORE.json")["roots"].values()) else "OPEN",
           "TARGET_FREEZE":"EXECUTED_PER_LANE",
           "GOVERNED_CAMPAIGN":"PASS" if set(actual)==expected and all(actual[k]["outcomes"] for k in expected) else "OPEN",
           "INDEPENDENT_QUALIFICATION":"OPEN",
           "FALSIFICATION":"HISTORICAL_AND_COMPILER_CONTROLS_REQUIRE_FULL_HARVEST",
           "DURABLE_PRODUCTS":"AWAITING_PUBLICATION",
           "LEGACY_FRESHNESS":"SEPARATE_REQUIRED_GATE",
           "POST_GREEN_HARVEST":"PARTIAL"}
    from .research_report import research_pass
    try:research=research_pass(products,alternate,out,epoch,qualified,early,legacy)
    except (ValueError,OSError,KeyError,TypeError) as exc:
        research={"recursive_disposition":"REJECTED_OR_MISSING_RESEARCH_RECEIPT","early_missing_lanes":["UNVERIFIED"],"early_rejected_evidence":1,
                  "reason":str(exc)[:1200]}
        rejected.append({"stage":"research-pass","reason":str(exc)[:1200]})
    gates["POST_GREEN_HARVEST"]="SCOPED_EVIDENCE_HARVEST_ONLY"
    statuses=Counter(r["status"] for r in outcomes)
    from .research_products import general_receipt,general_complete
    gen=general_receipt(general,epoch,products,executions,raw_alternate or alternate,
                        early_products,early,early_alternate)
    research["general_provider_disposition"]=gen["stopping_reason"]
    canary=epoch.get("scope")=="PRODUCTION_CANARY_ONLY"
    disposition=execution_disposition(expected,actual,qualified)
    if not canary and not early_audit["complete"]:
        rejected.append({"stage":"early-qualification","reason":"incomplete or deferred exact early proof population"})
    if not canary and not primary_audit["complete"]:
        rejected.append({"stage":"primary-qualification","reason":"incomplete exact primary proof population"})
    if not canary and not general_complete(gen):
        rejected.append({"stage":"general-provider","status":gen["stopping_reason"]})
    if rejected or research["early_missing_lanes"] or research["early_rejected_evidence"] or research["recursive_disposition"] not in {"NO_QUALIFIED_PROVIDERS","BOUNDED_GENERATIONS"}:
        disposition["disposition"]="PARTIAL_OR_BLOCKED_EXECUTION"
    campaign_disposition=disposition["disposition"]
    gates["GOVERNED_CAMPAIGN"]="PASS_BOUNDED_EXECUTION" if campaign_disposition=="COMPLETE_BOUNDED_EXECUTION" else "OPEN"
    if campaign_disposition=="COMPLETE_BOUNDED_EXECUTION":
        gates["INDEPENDENT_QUALIFICATION"]="PASS_FOR_BOUNDED_CANDIDATES_ONLY"
    # A bounded stop is a research result, not a global mathematical negative.
    summary={"schema":"OPICA_R7_MORNING_HANDOVER_V1","epoch":epoch,"coverage":coverage,
             "expected_lanes":sorted(expected),"received_lanes":sorted(actual),"missing_lanes":sorted(expected-set(actual)),
             "outcomes":dict(statuses),"qualified_compositions":len(qualified),"qualified_unique_primary_and_early":len(union),"qualified_new_conditionals":sum(r["status"]=="PROVED_NEW_CONDITIONAL" for r in qualified),
             "qualified_compressions":sum(r.get("accepted_compression",False) for r in qualified),
             "recursive_research":research,"gates":gates,"acceptance":"OPEN","RH":"OPEN","C1":"OPEN","Step4":"OPEN"}
    summary["rejected_evidence"]=rejected
    write(out/"PARTIAL_CHECKPOINTS.json",{"records":partial,"authority":"DIAGNOSTIC_ONLY"})
    write(out/"WORKFLOW_HARVEST.json",summary)
    from ..opica_round7_minimum_sufficient.source_execution_v8 import base_rows
    write(out/"SOURCE_BOUND_EXECUTIONS.json",{"epoch":epoch,"records":base_rows(planned,actual,qualified,execution_disposition) if not primary_audit["errors"] else [],"RH":"OPEN"})
    write(out/"CAMPAIGN_ACCEPTANCE.json",{"schema":"OPICA_R7_EXECUTION_DISPOSITION_V1","epoch":epoch,
          **disposition,"discovery_sha256":sha(products/"TRANSPORT_MANIFEST.json"),
          "compression_result":("ACCEPTED_COMPRESSIONS" if any(r.get("accepted_compression") for r in qualified)
             else "NO_ACCEPTED_SHORTER_CHAIN" if campaign_disposition=="COMPLETE_BOUNDED_EXECUTION"
             else "UNRESOLVED_INCOMPLETE_CAMPAIGN"),
          "release_acceptance":"OPEN","RH":"OPEN","mathematical_exhaustiveness":False})
    write(out/"QUALIFIED_COMPOSITIONS.json",{"records":[v["record"] for v in union],"scope":"EXACT_TARGET_ONLY","project_admission":"OPEN"})
    write(out/"RESEARCH_JOURNAL_INDEX.json",journal_index)
    write(out/"FALSIFICATION_LEDGER.json",{"historical":load(HERE/"historical_regressions.json"),
            "observed":[r for r in outcomes if not r.get("status","").startswith("STOCK_REPLAY")],
            "authority":"SCOPED_REJECTIONS_NOT_GLOBAL_IMPOSSIBILITY"})
    feedback=[]
    for r in qualified:
        if not r.get("accepted_compression"):continue
        feedback.append({"target":r["target"],"candidate":r["candidate"],"closure":r["closure"],
                         "next":"Re-evaluate downstream supplier/root interfaces under the same frozen target policy",
                         "admission":"REQUIRES_SEALED_PROVIDER_OVERLAY_BEFORE_REUSE"})
    from .feedback import cross_target_leads
    # Use a disposable copy for temporary SQL indices.
    import shutil
    working=out/"harvest-graph.sqlite";shutil.copyfile(products/"graph.sqlite",working)
    graph=Graph(working,existing=True)
    try: cross=cross_target_leads(qualified,planned,graph)
    finally:graph.db.close();working.unlink()
    write(out/"POST_GREEN_FEEDBACK.json",{"verified_leads":feedback,"cross_target_contacts":cross,
          "policy":"NO_UNREVIEWED_OBJECT_INJECTION"})
    # Inventory actual reusable engine code and its source hashes; mathematical
    # extraction still needs verified import cuts and a separate boundary review.
    components=[]
    for path in sorted(HERE.glob("*.py")):
        components.append({"path":path.relative_to(REPO).as_posix(),"sha256":sha(path),
                           "role":"DISCOVERY_OR_VERIFICATION_ENGINE","extraction":"REVIEW_REQUIRED"})
    write(out/"ENGINE_EXTRACTION_INVENTORY.json",{"components":components,"mathematical_cuts":load(products/"SHARED_CORE.json"),
          "boundary_decision":"PENDING_USER_REVIEW","attribution":load(HERE/"PROFILE.json")["attributed_port"]})
    lines=["# OPICA Round 7 — morning handover","","Exact source: "+epoch["head"],"",
           "RH / C1 / Step 4: OPEN. This is an execution harvest, not claim admission.","",
           f"Received research lanes: {len(actual)}/{len(expected)}.",
           f"Independently alternate-kernel checked compositions: {len(qualified)}.",
           f"Measured qualified compressions: {summary['qualified_compressions']}.","",
           "Campaign disposition: "+campaign_disposition,"","## Actual outcomes",""]
    lines += [f"- {k}: {v}" for k,v in sorted(statuses.items())]
    lines += ["","## Acceptance dispositions",""]+[f"- {k}: {v}" for k,v in gates.items()]
    lines += ["","## Highest-leverage follow-up","",
              "Inspect qualified supplier cuts and their complete dependency differences. Preserve historical countermodels.",
              "Review missing/blocked epochs and any resource-exhausted lanes. A no-match is not mathematical impossibility.",
              "Verify the full repository freshness and formal admission gates separately."]
    (out/"MORNING_HANDOVER.md").write_text("\n".join(lines)+"\n",encoding="utf-8")
    upstream=os.environ.get("UPSTREAM")
    if upstream:
        from .common import loads
        write(out/"UPSTREAM_JOB_STATUS.json",loads(upstream))
    from .research_products import produce
    from .acceptance import evaluate
    produce(products,out,epoch,[v["record"] for v in union],summary,general,gen)
    evaluate(products,out,epoch,summary,disposition,legacy,canonical,authority)
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    for k in ("products","executions","alternate","out"):a.add_argument(k,type=Path)
    a.add_argument("--early",type=Path);a.add_argument("--legacy",type=Path)
    a.add_argument("--general",type=Path);a.add_argument("--canonical",type=Path);a.add_argument("--authority",type=Path)
    a.add_argument("--raw-alternate",type=Path);a.add_argument("--early-products",type=Path);a.add_argument("--early-alternate",type=Path)
    x=a.parse_args();harvest(x.products,x.executions,x.alternate,x.out,x.early,x.legacy,x.general,x.canonical,x.authority,
                            x.raw_alternate,x.early_products,x.early_alternate)
