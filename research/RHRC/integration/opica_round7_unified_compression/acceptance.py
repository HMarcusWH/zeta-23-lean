"""Evaluate all fifteen release gates without conflating execution and proof."""
from .common import HERE,REPO,identity,load,require,sha,write
from .transport import verify

def evaluate(products,out,epoch,summary,disposition,legacy=None,canonical=None):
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
    gate("EPOCH_COVERAGE",epochs.get("historical_host_complete") is True and epochs.get("preimport_host_complete") is True
         and epochs.get("original_direct",{}).get("status")=="QUALIFIED_COMPLETE" and epochs.get("epoch_join")=="VERIFIED_COMPLETE",
         "Original large-runner supplier and cross-epoch identity remain separate gates",
         [legacy/"EPOCH_COVERAGE.json"] if legacy else [])
    gate("COMPILER_GRAPH",coverage.get("complete_graph") is True and not canary,
         "Complete compact-native compiler graph, not historical/original epoch coverage", [products/"SOURCE_COVERAGE.json"])
    gate("TYPE_ATLAS",coverage.get("complete_graph") is True and coverage.get("proposition_export_complete") is True and not canary,
         "Exact local public theorem types and independent proposition bodies", [products/"TYPE_ATLAS_INDEX.json",products/"PROPOSITION_INDEX.json"])
    plans=load(products/"CAMPAIGN_RESULTS.json")
    wanted={r["id"] for r in load(HERE/"TARGETS.json")["targets"]}
    frozen=not canary and {p["id"] for p in plans}==wanted and all(p.get("frozen") for p in plans)
    gate("FFBBP_CONTACTS",frozen and (products/"FFBBP_CONTACTS.jsonl").is_file(),
         "Scoped reviewed target contacts and exact menu recovery", [products/"FFBBP_CONTACTS.jsonl"])
    gate("OOL_FRONTIER",frozen and (products/"OOL_DISCOVERY_FRONTIER.json").is_file(),
         "Scoped route generation for the complete target inventory", [products/"OOL_DISCOVERY_FRONTIER.json"])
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
    write(out/"ROUND7_ACCEPTANCE.json",{"schema":"OPICA_R8_ACCEPTANCE_EVIDENCE_V1","epoch":epoch,"gates":statuses,
       "accepted":False,"open_gates":sorted(k for k,v in statuses.items() if v["status"]!="PASS"),
       "authority":"EVIDENCE_EVALUATION_NOT_PROJECT_ADMISSION","RH":"OPEN","C1":"OPEN","Step4":"OPEN"})
