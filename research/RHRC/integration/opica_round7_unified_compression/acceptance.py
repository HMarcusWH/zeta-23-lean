"""Evaluate all fifteen release gates without conflating execution and proof."""
from .common import HERE,REPO,identity,load,require,sha,write,digest
from .transport import verify

def discovery_receipt(products, authority, epoch):
    """Check independent global reconstruction against the exact producer bytes."""
    require(authority is not None and authority.is_file(), "independent global discovery receipt absent")
    verify(products)
    r = load(authority)
    plans = load(products / "CAMPAIGN_RESULTS.json")
    g = load(products / "GRAPH_FINGERPRINT.json")
    expected = {"status": "PASS_EXACT_RECONSTRUCTED_DISCOVERY", "targets": len(plans),
                "plans_sha256": digest(plans), "contacts_sha256": sha(products / "FFBBP_CONTACTS.jsonl"),
                "frontier_sha256": sha(products / "OOL_DISCOVERY_FRONTIER.json")}
    require(r["schema"] == "OPICA_R8_GLOBAL_FREEZE_V1" and r["epoch"] == g["epoch"] == epoch
            and r["graph_sha256"] == g["sha256"]
            and r["products_manifest_sha256"] == sha(products / "TRANSPORT_MANIFEST.json")
            and r["mandatory_scope_sha256"]==sha(products/"MANDATORY_SCOPE_AUDIT.json")
            and r["mandatory_scope_status"]==load(products/"MANDATORY_SCOPE_AUDIT.json")["status"]
            and r["independent_discovery"] == expected, "independent discovery source/product mismatch")
    require(len(r["targets"]) == len(plans)
            and {x["target"]: x["plan_sha256"] for x in r["targets"]} ==
                {x["id"]: digest(x) for x in plans}, "independent discovery target denominator differs")
    require(all(x["status"] == "COMPLETE_EXECUTION_CAPSULE" for x in r["targets"]),
            "independent target capsule coverage incomplete")
    return {"schema": "OPICA_R9_DISCOVERY_REVIEW_V1", "epoch": epoch,
            "authority_sha256": sha(authority), "replay": expected,
            "status": "PASS_INDEPENDENT_DISCOVERY_ONLY", "RH": "OPEN"}


def review_requirements(products, out, epoch, statuses, legacy):
    """Freeze real evidence denominators for later independent human review.

    A generated checklist is not a scientific verdict or a durable-store receipt.
    The final publication successor must bind the actual reviewed evidence.
    """
    from .transport import manifest
    reg = load(HERE / "historical_regressions.json")
    controls = [{**r, "status": "REQUIRES_REVIEW_OF_ACTUAL_REPLAY"} for r in reg["entries"]]
    historical = {}
    if legacy and (legacy / "LEGACY_WORKFLOW_HARVEST.json").is_file():
        try:
            verify(legacy)
            h = load(legacy / "LEGACY_WORKFLOW_HARVEST.json")
            require(h["identity"] == {k: epoch[k] for k in ("head", "tree")}, "legacy review source differs")
            historical = {"receipt_sha256": sha(legacy / "LEGACY_WORKFLOW_HARVEST.json"),
                          "jobs": h.get("actual_job_logs", []), "errors": h.get("errors", [])}
        except (ValueError, KeyError, OSError, TypeError) as exc:
            historical = {"status": "REJECTED_OR_MISSING", "reason": str(exc)[:1200]}
    candidates = load(out / "QUALIFIED_COMPOSITIONS.json").get("records", [])
    write(out / "FINAL_REVIEW_REQUIREMENTS.json", {
        "schema": "OPICA_R9_FINAL_REVIEW_REQUIREMENTS_V1", "epoch": epoch,
        "acceptance_statuses": statuses,
        "falsification": {"controls": controls, "legacy": historical,
            "candidates": [{"target": r["target"], "candidate": r["candidate"],
                "receipt_sha256": digest(r), "review": "PENDING"} for r in candidates],
            "required_checks": ["boundary_and_degenerate_cases", "normalization_and_scaling",
                "quantifier_order", "hidden_RH_equivalent_premises", "circularity",
                "matched_countermodels", "same_source_identity"]},
        "durable_products": {"producer_manifest_sha256": sha(products / "TRANSPORT_MANIFEST.json"),
            "review_output_inventory": manifest(out), "status": "AWAITING_INDEPENDENT_DURABLE_PUBLICATION",
            "required": ["immutable_location", "archive_digest", "complete_member_inventory",
                "retrieval_and_hash_recheck", "source_run_attempt", "retention_policy"]},
        "post_green": {"required_sections": ["formal_truth", "workflow_harvest", "what_changed",
            "upstream_implications", "downstream_implications", "resurrected_routes",
            "RH_relevant_hypotheses", "falsification_checks", "next_moves"],
            "status": "REQUIRES_INDEPENDENT_MATHEMATICAL_REVIEW"},
        "historical_routes":load(HERE/"HISTORICAL_REOPENING.json")["routes"],
        "primary_qualification_sha256":sha(out/"PRIMARY_QUALIFICATION_AUDIT.json"),
        "early_qualification_sha256":sha(out/"EARLY_QUALIFICATION.json"),
        "arithmetic_cut_frontier_sha256":sha(out/"ARITHMETIC_CUT_FRONTIER.json"),
        "manual_admission": "OPEN", "authority": "REVIEW_REQUIREMENTS_ONLY", "RH": "OPEN"})


def evaluate(products,out,epoch,summary,disposition,legacy=None,canonical=None,authority=None):
    statuses={}
    def gate(name,passed,reason,evidence=()):
        statuses[name]={"status":"PASS" if passed else "OPEN","reason":reason,
            "evidence":[{"path":p.name,"sha256":sha(p)} for p in evidence if p.is_file()]}
    canary=epoch.get("scope")=="PRODUCTION_CANARY_ONLY"
    source_ok=False
    try:
        from ..documentation_combined.merge_all_scope import validate_descendant
        r=validate_descendant(require_clean=True)
        source_ok=r["checked_commit"]==epoch["head"] and r["checked_tree"]==epoch["tree"]
        write(out/"SOURCE_SCOPE_RECEIPT.json",r)
    except (ValueError,OSError,KeyError,RuntimeError) as exc:
        write(out/"SOURCE_SCOPE_BLOCKER.json",{"reason":str(exc)[:1200]})
    gate("SOURCE_SCOPE",source_ok,"Exact committed source/tree and protected-path policy", [out/"SOURCE_SCOPE_RECEIPT.json"])
    coverage=summary["coverage"];status=load(products/"ROUND7_STATUS.json")
    gate("HISTORICAL_RECEIPTS",status.get("historical_receipts",{}).get("complete") is True,
         "Complete historical phase-link and archive checks", [products/"ROUND7_STATUS.json"])
    epochs={}
    if legacy and (legacy/"EPOCH_COVERAGE.json").is_file():
        try:verify(legacy);epochs=load(legacy/"EPOCH_COVERAGE.json")
        except (ValueError,OSError,KeyError):pass
    scope_receipt=load(products/"MANDATORY_SCOPE_AUDIT.json")
    scope_ok=scope_receipt["epoch"]==epoch and scope_receipt["status"]=="PASS_MANDATORY_ROOTS_WITHOUT_EXTERNAL_ORIGINAL"
    cross=load(out/"PREIMPORT_CROSSWALK_SUMMARY.json") if (out/"PREIMPORT_CROSSWALK_SUMMARY.json").is_file() else {}
    epoch_ok=(epochs.get("historical_host_complete") is True and epochs.get("preimport_host_complete") is True
              and not epochs.get("host_errors") and cross.get("partitions")==[0,1] and not cross.get("errors") and cross.get("counts")
              and epochs.get("original_direct",{}).get("status")=="OPTIONAL_HISTORICAL_NOT_EXECUTED")
    gate("EPOCH_COVERAGE",bool(scope_ok and epoch_ok and not canary),
         "Mandatory local closure and two authenticated historical censuses; type/edge mismatches retained, no cross-epoch proof reuse; original direct route optional",
         [products/"MANDATORY_SCOPE_AUDIT.json",out/"PREIMPORT_CROSSWALK_SUMMARY.json"]+([legacy/"EPOCH_COVERAGE.json"] if legacy else []))
    gate("COMPILER_GRAPH",coverage.get("complete_graph") is True and not canary,
         "Complete compact-native compiler graph, not historical/original epoch coverage", [products/"SOURCE_COVERAGE.json"])
    gate("TYPE_ATLAS",coverage.get("complete_graph") is True and coverage.get("proposition_export_complete") is True and not canary,
         "Exact local public theorem types and independent proposition bodies", [products/"TYPE_ATLAS_INDEX.json",products/"PROPOSITION_INDEX.json"])
    plans=load(products/"CAMPAIGN_RESULTS.json")
    wanted={r["id"] for r in load(HERE/"TARGETS.json")["targets"]}
    frozen=not canary and {p["id"] for p in plans}==wanted and all(p.get("frozen") for p in plans)
    discovery_ok=False
    try:
        replay=discovery_receipt(products,authority,epoch)
        write(out/"DISCOVERY_REPLAY_RECEIPT.json",replay)
        discovery_ok=True
    except (ValueError,OSError,KeyError,TypeError) as exc:
        write(out/"DISCOVERY_REPLAY_BLOCKER.json",{"reason":str(exc)[:1200]})
    gate("FFBBP_CONTACTS",frozen and discovery_ok,
         "Independent full-contact replay and exact frozen menu recovery", [products/"FFBBP_CONTACTS.jsonl",out/"DISCOVERY_REPLAY_RECEIPT.json"])
    gate("OOL_FRONTIER",frozen and discovery_ok,
         "Independent exact route replay for the complete target inventory", [products/"OOL_DISCOVERY_FRONTIER.json",out/"DISCOVERY_REPLAY_RECEIPT.json"])
    roots=load(products/"SHARED_CORE.json")["roots"]
    gate("SHARED_CORE",not canary and bool(roots) and all(r["status"]=="COMPLETE_GRAPH_CLOSURE" for r in roots.values()),
         "Exact root closures and common/exclusive measurements", [products/"SHARED_CORE.json"])
    gate("TARGET_FREEZE",frozen and disposition["transport_execution_complete"] and
         not summary.get("rejected_evidence") and not any(k.startswith("BLOCKED_INDEPENDENT_TYPE_FREEZE") for k in summary["outcomes"]),
         "Exact freeze and independent compiler target replay", [products/"CAMPAIGN_RESULTS.json",out/"WORKFLOW_HARVEST.json"])
    complete=disposition["disposition"]=="COMPLETE_BOUNDED_EXECUTION" and not canary
    gate("GOVERNED_CAMPAIGN",complete,"Bounded planned research with no missing/blocked lanes or unqualified candidates",
         [out/"CAMPAIGN_ACCEPTANCE.json"])
    gate("INDEPENDENT_QUALIFICATION",complete and disposition["qualification_complete"],
         "All planned proof candidates independently checked; deferred candidates remain open", [out/"QUALIFIED_COMPOSITIONS.json"])
    gate("FALSIFICATION",False,"Historical countermodels and all new candidate-specific scientific dispositions require full independent review",
         [out/"FALSIFICATION_LEDGER.json"])
    gate("DURABLE_PRODUCTS",False,"Run artifacts retained; separate reviewed durable publication receipt required")
    fresh=False
    if canonical and (canonical/"canonical-freshness.json").is_file():
        try:
            from ..documentation_combined import merge_all_scope as scope
            _,active,_=scope.baseline(REPO);r=load(canonical/"canonical-freshness.json")
            fresh=(r["checked_commit"]==epoch["head"] and r["checked_tree"]==epoch["tree"] and
                   r["candidate_regeneration"]==r["candidate_check"]==r["current_head_freshness"]=="PASS"
                   and not r["changed_generated_paths"] and len(active)==77 and r["frozen_product_count"]==4
                   and r["generated_sha256"]=={p:sha(REPO/p) for p in sorted(active)})
        except (ValueError,OSError,KeyError,RuntimeError):fresh=False
    gate("LEGACY_FRESHNESS",fresh,"Exact-head generated-only candidate replay and current committed hashes",
         [canonical/"canonical-freshness.json"] if canonical else [])
    gate("POST_GREEN_HARVEST",False,"Automated exact-scope harvest is available; mathematical interpretation and complete workflow review remain mandatory",
         [out/"POST_GREEN_RESEARCH.md",out/"PROVIDER_GENERATIONS.json"])
    require(set(statuses)==set(load(HERE/"ACCEPTANCE.json")["required"]),"acceptance gate inventory differs")
    review_requirements(products,out,epoch,statuses,legacy)
    write(out/"ROUND7_ACCEPTANCE.json",{"schema":"OPICA_R8_ACCEPTANCE_EVIDENCE_V1","epoch":epoch,"gates":statuses,
       "accepted":False,"open_gates":sorted(k for k,v in statuses.items() if v["status"]!="PASS"),
       "authority":"EVIDENCE_EVALUATION_NOT_PROJECT_ADMISSION","RH":"OPEN","C1":"OPEN","Step4":"OPEN"})
