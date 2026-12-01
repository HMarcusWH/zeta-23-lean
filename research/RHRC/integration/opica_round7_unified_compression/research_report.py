"""Evidence-linked historical reopening and post-green research harvest."""
from .common import HERE,load,write,require
from .transport import verify,verify_recursive

def research_pass(products,alternate,out,epoch,qualified,early=None,legacy=None):
    provenance=load(products/"PREIMPORT_PROVENANCE.json")
    require(provenance["current"]=={k:epoch[k] for k in ("head","tree")},"preimport provenance source mismatch")
    write(out/"PREIMPORT_PROVENANCE.json",provenance)
    path=alternate/"generations"
    recursive={"records":[],"stopping_reason":"BLOCKED_RECURSIVE_RECEIPT_UNAVAILABLE","RH":"OPEN"}
    if (path/"RECURSIVE_GENERATIONS.json").is_file():
        recursive=verify_recursive(alternate)
        require(recursive["epoch"]==epoch and recursive["RH"]=="OPEN","recursive receipt epoch differs")
    write(out/"RECURSIVE_GENERATIONS.json",recursive)
    from .common import digest
    initial={(q["target"],q["candidate"]):digest(q) for q in qualified}
    rec=[];accepted={};rejected=[]
    for row in sorted(recursive["records"],key=lambda x:x.get("generation",0)):
        try:
            require(row["epoch"]==epoch and initial.get((row["provider_target"],row["provider_candidate"]))==row["provider_receipt_sha256"],"unqualified recursive provider")
            require(row["generation"]>=1 and len(row["path"])>=2 and len(set(row["path"]))==len(row["path"]),"recursive path invalid")
            if row["generation"]>1:
                parent=accepted.get(row.get("qualified_parent_sha256"))
                require(parent is not None and parent["generation"]+1==row["generation"]
                        and row["path"][:len(parent["path"])]==parent["path"]
                        and row["provider_receipt_sha256"]==parent["provider_receipt_sha256"],"recursive parent chain differs")
            if row["status"]=="PROVED_RECOMPOSED_COMPRESSED" and row["alternate_kernel"]=="PASS":
                require(row["independent_stock_replay"] and row["closure"]["strict_reduction"],"recursive acceptance incomplete")
                accepted[digest(row)]=row;rec.append(row)
        except (ValueError,KeyError,TypeError) as exc:rejected.append({"candidate":row.get("candidate"),"reason":str(exc)[:1000]})
    if rejected:recursive["stopping_reason"]="PARTIAL_OR_BLOCKED_GENERATIONS"
    write(out/"RECURSIVE_REJECTIONS.json",{"rejected":rejected,"authority":"DIAGNOSTIC_ONLY"})
    qualified_targets={q["target"] for q in qualified}
    reopened=[]
    for route in load(HERE/"HISTORICAL_REOPENING.json")["routes"]:
        observed=sorted(qualified_targets.intersection(route["targets"]))
        reopened.append({**route,"qualified_exact_targets":observed,
                         "exact_closure_target_qualified":bool(route["closure"] and route["closure"] in observed),
                         "historical_route_disposition":"OPEN_REQUIRES_SCOPE_AND_COUNTERMODEL_REVIEW"})
    write(out/"HISTORICAL_REOPENING.json",{"routes":reopened,"RH":"OPEN","authority":"EXACT_TARGETS_ONLY"})
    early_rows=[]
    if early and early.is_dir():
        for folder in sorted(early.iterdir()):
            if not (folder/"EXECUTION_RESULTS.json").is_file():continue
            from .journal_adapter import verify_execution
            try:row=verify_execution(folder,epoch)
            except (ValueError,OSError,KeyError,TypeError) as exc:
                early_rows.append({"artifact":folder.name,"status":"REJECTED_EARLY_EVIDENCE","reason":str(exc)[:1500]})
                continue
            early_rows.append({"lane":row["lane"],"outcomes":row["outcomes"],"authority":"EARLY_STOCK_RECEIPT; SEE_EARLY_QUALIFICATION_FOR_INDEPENDENT_VERDICTS"})
    write(out/"FRONTIER_DISPOSITION.json",{"executions":early_rows,"scope":"SEPARATE_EARLY_FRONTIER","RH":"OPEN"})
    epochs={}
    if legacy and (legacy/"EPOCH_COVERAGE.json").is_file():
        verify(legacy);epochs=load(legacy/"EPOCH_COVERAGE.json")
    if legacy and (legacy.parent/"r7-host-lanes").is_dir():
        from .provenance import preimport_crosswalk
        from .dependency_graph import Graph
        import shutil
        working=out/"crosswalk.sqlite";shutil.copyfile(products/"graph.sqlite",working)
        g=Graph(working,existing=True)
        try:preimport_crosswalk(g,legacy.parent/"r7-host-lanes",out)
        finally:g.db.close();working.unlink()
    lines=["# Post-Green Research Pass — exact receipt scope","",
           "RH, C1 and Step 4 remain OPEN. This is not independent mathematical review.","",
           "## What became formally true (exact candidate scope)",""]
    lines += [f"- {q['target']}: {q['status']}; candidate {q['candidate']}" for q in qualified] or ["- No alternate-qualified target received."]
    lines += ["","## Workflow harvest","",f"- Early frontier lanes received: {len(early_rows)}.",
              f"- Recursive qualified strict reductions: {len(rec)}; stop: {recursive['stopping_reason']}.",
              f"- Pre-import compiler census complete: {epochs.get('preimport_host_complete',False)}.",
              "- Historical workflow metadata alone is not scientific replay authority.","",
              "## What changed / upstream implications","",
              "- Inspect exact removed dependencies and first attributed crossing edges, not names or source line counts.",
              "- Source-module provenance is not cross-epoch theorem identity or a measure of mathematical necessity.","",
              "## Downstream implications / composition",""]
    lines += [f"- {q['target']}: {' -> '.join(q['path'])}" for q in rec] or ["- No qualified recursive compression received."]
    lines += ["","## Resurrected routes / RH-relevant leads",""]
    lines += [f"- {r['id']}: {', '.join(r['qualified_exact_targets']) or 'no qualified target'}; {r['historical_route_disposition']}. {r['blocker']}" for r in reopened]
    lines += ["","## Falsification and highest-leverage next moves","",
              "- Re-read exact qualified statements and test the changed premise against the named historical countermodel.",
              "- Prioritize independently qualified pressure-point reductions and unresolved first-donor edges.",
              "- Revisit resource-exhausted and incomplete lanes; bounded failure is not global impossibility."]
    (out/"POST_GREEN_RESEARCH.md").write_text("\n".join(lines)+"\n",encoding="utf-8")
    expected_early=set() if epoch.get("scope")=="PRODUCTION_CANARY_ONLY" else set(load(HERE/"SEARCH_BUDGETS.json")["frontier_targets"])
    observed_early={r["lane"] for r in early_rows if "lane" in r}
    duplicate_early=len([r for r in early_rows if "lane" in r])!=len(observed_early)
    blocked_early=sum(1 for r in early_rows if "lane" in r and (not r["outcomes"] or any(x["status"].startswith(("BLOCKED","UNRESOLVED","RESOURCE","DEADLINE")) for x in r["outcomes"])))
    return {"recursive_disposition":recursive["stopping_reason"],"qualified_recursive_compressions":len(rec),
            "early_frontier_lanes":len(observed_early),"early_missing_lanes":sorted(expected_early-observed_early),
            "early_rejected_evidence":sum("lane" not in r for r in early_rows)+int(duplicate_early)+blocked_early,
            "preimport_compiler_complete":epochs.get("preimport_host_complete",False)}
