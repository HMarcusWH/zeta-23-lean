"""Independent accounting of actual MSM artifacts, including every absent lane."""
from __future__ import annotations
import argparse,os,shutil
from pathlib import Path
from .policy import OPEN,read,targets,policy_digest,check_contract
from .benchmark import trial_keys,measurement
from .dispositions_v2 import complete_search,summarize
from .evidence_v2 import verify_attempts,reference_measure,cell_disposition,verify_lane_provider
from .compiler import check_graph
from ..opica_round7_unified_compression.dependency_graph import Graph
from ..opica_round7_unified_compression.common import identity,load,loads,require,write,sha,digest,canonical,safe_output
from ..opica_round7_unified_compression.transport import verify,seal
from ..opica_round7_unified_compression.qualification_audit import stock_receipt
from ..opica_round7_unified_compression.alternate import check_log

def checked(path,name):
    verify(path);r=load(path/name);e=r["epoch"]
    require(all(e[k]==v for k,v in identity().items()) and e["policy_sha256"]==policy_digest()
        and e["run"]==os.environ.get("GITHUB_RUN_ID") and e["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT"),"MSM artifact epoch differs")
    return r

def proof(folder,row,graph=None,reference=None,providers=()):
    verify(folder);require(load(folder/"TARGET_RESULT.json")==row,"target result differs")
    verify_attempts(folder,row,graph,reference,providers)
    if row["status"]!="QUALIFIED_EXACT_PROPOSITION":return None
    q=folder/row["qualification_path"]
    require(q.resolve().is_relative_to(folder.resolve()),"qualification path escape")
    verify(q);r=load(q/"QUALIFICATION.json");require(r==row["qualified"] and r["alternate_kernel"]=="PASS","qualification wrapper differs")
    p=load(folder/"FROZEN_PLAN.json");require(digest(p["frozen"])==p["freeze_sha256"]==r["freeze_sha256"],"freeze mismatch")
    from .execution import source
    body=source(p["frozen"],row["selected_candidate"],providers)
    a,m=stock_receipt(q/"producer",body)
    for f in ("independent","fresh-stock"):
        b,n=stock_receipt(q/f,body);require(a==b and m==n,"independent stock replay differs")
    require(digest(a)==r["compiler_result_sha256"] and digest(sorted(m-{"OpicaAttempt.result"}))==r["membership_sha256"],"actual proof closure differs")
    require(all(sha(q/f/"STOCK_REPLAY.json")==x for f,x in r["proof_receipts"].items()) and sha(q/"comparator.log")==r["alternate_log_sha256"],"qualification hashes differ")
    check_log(q/"comparator.log")
    return {"target":row["id"],"epoch":p["frozen"]["epoch"],"type_sha256":r["type_sha256"],"proof_sha256":r["proof_sha256"],
            "scope":r["proof_scope"],"closure":r["closure"],"receipt_sha256":sha(q/"QUALIFICATION.json"),
            "authority":"RAW_RECEIPTS_RECONCILED_NOT_PROJECT_ADMISSION"}

def collect(root,out):
    out=safe_output(out);gates={k:{"status":"OPEN"} for k in read("ACCEPTANCE.json")["required"]}
    errors=[];target_rows={};cells={};bench={};proofs=[];waves=[];contacts=None;corpus=None;historical=None
    cell_ok={};bench_ok={};graph=None;reference=None;lane_rows={};providers=[]
    graph_copy=out/"working-harvest.sqlite"
    try:
        ep=check_graph(root/"graph")
        require(ep["run"]==os.environ.get("GITHUB_RUN_ID") and ep["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT"),"harvest graph attempt differs")
        shutil.copyfile(root/"graph/graph.sqlite",graph_copy)
        graph=Graph(graph_copy,existing=True)
        reference=reference_measure(graph)
    except (ValueError,OSError,KeyError,TypeError,RuntimeError) as exc:errors.append({"artifact":"graph","reason":str(exc)[:1500]})
    def accept(k,evidence):gates[k]={"status":"PASS","authority":"EXACT_SCOPE_ONLY","evidence":evidence}
    check_contract();accept("MSM_SCOPE","sealed source contract")
    for folder in sorted(root.iterdir()) if root.is_dir() else []:
        if not folder.is_dir():continue
        try:
            if (folder/"MSM_LANE.json").is_file():
                q=checked(folder,"MSM_LANE.json")
                for r in q["records"]:
                    require(r["id"] not in lane_rows,"duplicate target")
                    lane_rows[r["id"]]=(folder/"targets"/r["id"],r)
            elif (folder/"MSM_ABLATION_PARTITION.json").is_file():
                q=checked(folder,"MSM_ABLATION_PARTITION.json")
                for r in q["records"]:
                    cid=r["cell"]["id"];require(cid not in cells,"duplicate cell")
                    if (folder/cid).is_dir():
                        require(graph is not None and reference is not None,"ablation graph unavailable")
                        p=proof(folder/cid,r["result"],graph,reference)
                        if p:proofs.append(p)
                    else:require(not complete_search(r["result"]) and r["result"]["status"]!="QUALIFIED_EXACT_PROPOSITION","completed ablation artifact absent")
                    cells[cid]=r
                    require(graph is not None and reference is not None,"ablation reference unavailable")
                    cell_ok[cid]=cell_disposition(folder,r,graph,reference)
            elif (folder/"MSM_BENCHMARK_PARTITION.json").is_file():
                q=checked(folder,"MSM_BENCHMARK_PARTITION.json")
                for r in q["records"]:
                    k=(r["target"],r["system"],r["cache"],r["rep"]);require(k not in bench,"duplicate trial");bench[k]=r
                    if r["system"]=="MSM" and "result" in r:
                        require(graph is not None,"benchmark graph unavailable")
                        work=folder/(str(r["rep"])+"-"+r["cache"])
                        require(r["result"]["id"]=="benchmark-"+r["target"] and r["status"]==r["result"]["status"],
                                "benchmark trial target differs")
                        proof(work/"trial",r["result"],graph)
                        actual=measurement(work,r["result"])
                        require(actual==r["measurements"] and actual["trial_elapsed_ms"]==r["elapsed_ms"],
                                "benchmark raw measurements differ")
                        bench_ok[k]=actual["complete"]
                    else:bench_ok[k]=False
            elif (folder/"MSM_PROVIDER_EXCHANGE.json").is_file():waves.append(checked(folder,"MSM_PROVIDER_EXCHANGE.json"))
            elif (folder/"MSM_MINIMAL_SUFFICIENT_INTERFACES.json").is_file():
                contacts=checked(folder,"MSM_MINIMAL_SUFFICIENT_INTERFACES.json")
                historical=checked(folder,"MSM_HISTORICAL_CONTACTS.json")
            elif (folder/"MSM_CORPUS.json").is_file():
                verify(folder);corpus=load(folder/"MSM_CORPUS.json")
                require(all(corpus[k]==v for k,v in identity().items()) and corpus["policy_sha256"]==policy_digest()
                        and corpus["run"]==os.environ.get("GITHUB_RUN_ID") and corpus["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT")
                        and corpus["source_mapping_sha256"]==sha(folder/"MSM_HISTORICAL_MAPPING.json"),"corpus source differs")
            elif (folder/"MSM_GRAPH_RECEIPT.json").is_file():
                verify(folder);r=checked(folder,"MSM_GRAPH_RECEIPT.json")
                require(r["status"]=="PASS_INDEPENDENT_JOIN" and len(r["definition_exports"])==2 and
                        set(r["types"])=={x["root"] for x in targets()},"independent definition denominator differs")
                accept("MSM_S1_TYPES",sha(folder/"MSM_GRAPH_RECEIPT.json"))
        except (ValueError,OSError,KeyError,TypeError,RuntimeError) as exc:errors.append({"artifact":folder.name,"reason":str(exc)[:1500]})
    # Ordinary lanes have named providers which are not present in the base
    # compiler graph. Reconcile them in dependency order on a disposable copy.
    try:
        require(graph is not None,"independent target graph unavailable")
        wanted={t["id"]:t for t in targets()}
        pending=dict(lane_rows)
        while pending:
            ready=[]
            for key,(folder,row) in pending.items():
                require(key in wanted and row["target"]==wanted[key],"unreviewed lane target")
                plan=load(folder/"FROZEN_PLAN.json") if (folder/"FROZEN_PLAN.json").is_file() else {}
                f=plan.get("frozen",{})
                donors={r["declaration"] for r in f.get("constant_table",[]) if r["declaration"].startswith("R8Provider_")}
                if donors<={p["declaration"] for p in providers}:ready.append(key)
            require(ready,"unverified named supplier or dependency cycle")
            for key in sorted(ready):
                folder,row=pending.pop(key)
                if folder.is_dir():
                    p=proof(folder,row,graph,providers=providers)
                    if p:proofs.append(p)
                    if row.get("provider"):providers.append(verify_lane_provider(folder,row,graph,providers))
                else:require(not complete_search(row) and row["status"]!="QUALIFIED_EXACT_PROPOSITION","completed target artifact absent")
                target_rows[key]=row
    except (ValueError,OSError,KeyError,TypeError,RuntimeError) as exc:errors.append({"artifact":"ordinary-lane-reconciliation","reason":str(exc)[:1500]})
    finally:
        if graph is not None:graph.db.close()
        graph_copy.unlink(missing_ok=True)
    # The currently unimplemented or externally blocked gates are never hidden.
    for key,reason in {
        "MSM_PROVIDER_GENERATIONS":"Independent exchange-wave replay and origin qualification still required",
        "MSM_BENCHMARK":"Historical/V9/V10 comparable trials and complete measurement receipts still required",
        "MSM_FALSIFICATION":"Full source-bound historical control replay still required",
        "MSM_EXTRACTION":"Scientific extraction review still required",
        "MSM_DURABLE_EVIDENCE":"Post-execution immutable archive and independent readback required",
        "MSM_SCIENTIFIC_HARVEST":"Independent post-green review and claim admission required"}.items():
        if gates[key]["status"]=="OPEN":gates[key]["reason"]=reason
    wanted={r["id"]:r for r in targets()};require(set(target_rows)<=set(wanted),"unreviewed target")
    results=[target_rows.get(k,{"id":k,"status":"NOT_EXECUTED_OR_ARTIFACT_MISSING"}) for k in wanted]
    s1=[*read("TARGETS.json")["mandatory_s1"],"s1-composed-rh"]
    if all(k in target_rows and complete_search(target_rows[k]) for k in s1):
        accept("MSM_S1_CAMPAIGN","complete bounded execution of five separate goals and terminal composition")
    if corpus and corpus["complete"]:accept("MSM_CORPUS","all required source bytes indexed")
    if corpus and contacts and historical:
        binding=all(x["corpus_manifest_sha256"]==corpus["manifest_sha256"] and
                    x["source_mapping_sha256"]==corpus["source_mapping_sha256"] for x in (contacts,historical))
        expected_templates={(t["template_id"],tid) for t in read("INTERFACE_TEMPLATES.json")["templates"] for tid in t["targets"]}
        actual_templates={(r["template"],r["target"]) for r in contacts["records"]}
        if binding and actual_templates==expected_templates and len(contacts["records"])==len(expected_templates):
            accept("MSM_REQUIREMENT_SEARCH","complete frozen typed contact enumeration, no new theorem implied")
        expected_leads={x["id"]:x for x in read("HISTORICAL_LEADS.json")["leads"]}
        actual_leads={r["id"]:r for r in historical["records"]}
        if binding and len(actual_leads)==len(historical["records"]) and set(actual_leads)==set(expected_leads) and all(
                not spec["mandatory"] or (actual_leads[k]["source_locators"] and actual_leads[k]["status"]=="SOURCE_BOUND_FROZEN_TARGET"
                    and actual_leads[k]["target_type_sha256"]) for k,spec in expected_leads.items()):
            accept("MSM_HISTORICAL_RECOVERY","reviewed source locators and exact frozen types for mandatory historical leads")
    cell_policy={x["id"]:x for x in read("ABLATION_POLICY.json")["cells"]}
    require(set(cells)<=set(cell_policy),"unreviewed cell")
    for cid,r in cells.items():require(r["cell"]==cell_policy[cid],"cell policy differs")
    ab=[cells.get(k,{"cell":v,"result":{"id":k,"status":"NOT_EXECUTED_OR_ARTIFACT_MISSING"}}) for k,v in cell_policy.items()]
    if set(cell_ok)==set(cell_policy) and all(cell_ok.values()):
        accept("MSM_ABLATION","all 120 frozen cells independently accounted for in their own comparison scope")
    require(set(bench)<=set(trial_keys()),"unreviewed benchmark trial")
    if set(bench_ok)==set(trial_keys()) and all(bench_ok.values()):
        accept("MSM_BENCHMARK","all frozen trials independently reconstructed and measured")
    trials=[bench.get(k,{"target":k[0],"system":k[1],"cache":k[2],"rep":k[3],"status":"NOT_EXECUTED_OR_ARTIFACT_MISSING"}) for k in trial_keys()]
    # Do not infer metrics, historical equivalence or dominance from missing measurements.
    pareto={"records":proofs,"dominance":"NOT_ASSERTED_UNTIL_COMPLETE_SAME_TYPE_EPOCH_METRICS","claims":OPEN}
    if errors:
        for k in gates:gates[k]={"status":"OPEN","reason":"artifact reconciliation errors"}
    upstream=loads(os.environ.get("UPSTREAM","{}"))
    required_jobs={"msm-intake","msm-discovery","msm-lanes","msm-composition","msm-ablation","msm-benchmark","msm-exchange"}
    # Extraction and scientific interpretation follow the bounded execution.
    # They remain OPEN, never manufacture a proof or hold archival transport hostage.
    execution_gates=set(gates)-{"MSM_DURABLE_EVIDENCE","MSM_SCIENTIFIC_HARVEST","MSM_EXTRACTION"}
    missing_targets=sorted(set(wanted)-set(target_rows))
    incomplete_targets=sorted(k for k,r in target_rows.items() if not complete_search(r))
    complete=(not errors and not missing_targets and not incomplete_targets and set(cells)==set(cell_policy)
              and set(bench)==set(trial_keys()) and required_jobs<=set(upstream)
              and all(upstream[k]["result"]=="success" for k in required_jobs)
              and all(gates[k]["status"]=="PASS" for k in execution_gates))
    write(out/"MSM_EXECUTION_DISPOSITION.json",{"schema":"OPICA_MSM_EXECUTION_V2",**identity(),
          "run":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
          "policy_sha256":policy_digest(),"disposition":"COMPLETE_BOUNDED_EXECUTION" if complete else "PARTIAL_OR_BLOCKED_EXECUTION",
          "missing_targets":missing_targets,"incomplete_targets":incomplete_targets,"missing_cells":sorted(set(cell_policy)-set(cells)),
          "incomplete_cells":sorted(k for k in cells if not cell_ok.get(k)),"missing_benchmark_trials":len(set(trial_keys())-set(bench)),
          "open_execution_gates":sorted(k for k in execution_gates if gates[k]["status"]!="PASS"),
          "upstream":upstream,"errors":errors,"claims":OPEN})
    write(out/"MSM_ACCEPTANCE.json",{"schema":"OPICA_MSM_ACCEPTANCE_RECEIPT_V1",**identity(),"policy_sha256":policy_digest(),
         "run":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"gates":gates,"errors":errors,
         "status":"OPEN","claims":OPEN,"automatic_merge":False})
    write(out/"MSM_S1_RESEARCH_CONTRACT.json",{"records":results,"claims":OPEN})
    write(out/"MSM_ARITHMETIC_ABLATION.json",{"records":ab,"claims":OPEN})
    write(out/"MSM_RECURSIVE_IMPROVEMENT_BENCHMARK.json",{"records":trials,"claims":OPEN})
    write(out/"MSM_PROOF_PARETO_FRONTIER.json",pareto)
    write(out/"MSM_PROVIDER_EXCHANGE.json",{"records":waves,"claims":OPEN})
    write(out/"MSM_MINIMAL_SUFFICIENT_INTERFACES.json",contacts or {"status":"MISSING","claims":OPEN})
    write(out/"MSM_CORPUS.json",corpus or {"status":"MISSING","complete":False})
    if historical:write(out/"MSM_HISTORICAL_CONTACTS.json",historical)
    write(out/"MSM_ENGINE_EXTRACTION_MANIFEST.json",{"qualified":proofs,"status":"SOURCE_AND_INTERFACE_REVIEW_REQUIRED","claims":OPEN})
    write(out/"MSM_FALSIFICATION_LEDGER.json",{"errors":errors,"status":"FULL_CONTROL_REPLAY_AND_SIGNED_REVIEW_REQUIRED","claims":OPEN})
    with (out/"MSM_WORK_LEDGER.jsonl").open("xb") as f:
        for r in results+ab+trials:f.write(canonical(r))
    with (out/"MSM_HISTORICAL_MATH_INVENTORY.jsonl").open("xb") as f:
        for r in (historical["records"] if historical else read("HISTORICAL_LEADS.json")["leads"]):f.write(canonical(r))
    with (out/"MSM_SOURCE_CROSSWALK.jsonl").open("xb") as f:
        for r in read("ANCHORS.json")["repository"]:f.write(canonical(r))
    (out/"MSM_HANDOVER.md").write_text("# Minimum Sufficient Mathematics\n\n"
        +f"Exact research source: {identity()['head']}\n\n"
        +f"Observed target rows: {len(target_rows)}/{len(wanted)}; ablation cells: {len(cells)}/120; benchmark trials: {len(bench)}/{len(trials)}.\n\n"
        +f"Raw proof receipts reconciled: {len(proofs)}. Errors: {len(errors)}.\n\n"
        +"RH, C1 and Step 4 remain OPEN. A missing result is not mathematical impossibility.\n")
    seal(out)

def combine(base,msm,out):
    out=safe_output(out);errors=[];bg={};mg={};be=None;me=None
    try:
        verify(base);b=load(base/"ROUND7_ACCEPTANCE.json");bg=b["gates"]
        require(set(bg)==set(load(Path(__file__).parent.parent/"opica_round7_unified_compression/ACCEPTANCE.json")["required"]),"base gate denominator differs")
        require(all(b["epoch"][k]==v for k,v in identity().items())
                and b["epoch"]["run"]==os.environ.get("GITHUB_RUN_ID")
                and b["epoch"]["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT"),"base harvest head/run differs")
        be=load(base/"CAMPAIGN_ACCEPTANCE.json")
    except (ValueError,OSError,KeyError,TypeError) as exc:errors.append({"base":str(exc)})
    try:
        verify(msm);r=load(msm/"MSM_ACCEPTANCE.json");mg=r["gates"]
        require(set(mg)==set(read("ACCEPTANCE.json")["required"]) and all(r[k]==v for k,v in identity().items())
                and r["run"]==os.environ.get("GITHUB_RUN_ID") and r["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT")
                and r["policy_sha256"]==policy_digest(),"MSM harvest differs")
        me=load(msm/"MSM_EXECUTION_DISPOSITION.json")
        require(all(me[k]==r[k] for k in ("head","tree","run","attempt","policy_sha256")),"MSM execution receipt differs")
    except (ValueError,OSError,KeyError,TypeError) as exc:errors.append({"msm":str(exc)})
    write(out/"COMBINED_ACCEPTANCE.json",{"schema":"OPICA_MSM_COMBINED_V1",**identity(),"expected_gates":28,
       "base_gates":bg,"msm_gates":mg,"errors":errors,"status":"OPEN","claims":OPEN,"manual_review_required":True,
       "run":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
       "bounded_execution_complete":not errors and be is not None and me is not None
           and be.get("disposition")==me.get("disposition")=="COMPLETE_BOUNDED_EXECUTION",
       "base_harvest_sha256":sha(base/"TRANSPORT_MANIFEST.json") if (base/"TRANSPORT_MANIFEST.json").is_file() else None,
       "msm_harvest_sha256":sha(msm/"TRANSPORT_MANIFEST.json") if (msm/"TRANSPORT_MANIFEST.json").is_file() else None})
    seal(out)

def bounded_gate(directory):
    verify(directory);r=load(directory/"COMBINED_ACCEPTANCE.json")
    require(r["expected_gates"]==28 and not r["errors"] and r["claims"]==OPEN
            and all(r[k]==v for k,v in identity().items())
            and r["run"]==os.environ.get("GITHUB_RUN_ID") and r["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT")
            and r["bounded_execution_complete"] is True,"combined bounded execution incomplete; inspect retained evidence")
    require(len(r["base_gates"])==15 and len(r["msm_gates"])==13 and r["status"]=="OPEN","combined gate denominator or authority differs")

if __name__=="__main__":
    a=argparse.ArgumentParser();s=a.add_subparsers(dest="mode",required=True)
    c=s.add_parser("collect");c.add_argument("root",type=Path);c.add_argument("out",type=Path)
    b=s.add_parser("combine")
    for n in ("base","msm","out"):b.add_argument(n,type=Path)
    x=a.parse_args()
    if x.mode=="collect":collect(x.root,x.out)
    else:combine(x.base,x.msm,x.out)
