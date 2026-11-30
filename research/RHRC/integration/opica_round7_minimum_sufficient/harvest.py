"""Independent accounting of actual MSM artifacts, including every absent lane."""
from __future__ import annotations
import argparse,os
from pathlib import Path
from .policy import OPEN,read,targets,policy_digest,check_contract
from .benchmark import trial_keys
from ..opica_round7_unified_compression.common import identity,load,loads,require,write,sha,digest,canonical,safe_output
from ..opica_round7_unified_compression.transport import verify,seal
from ..opica_round7_unified_compression.qualification_audit import stock_receipt
from ..opica_round7_unified_compression.alternate import check_log

def checked(path,name):
    verify(path);r=load(path/name);e=r["epoch"]
    require(all(e[k]==v for k,v in identity().items()) and e["policy_sha256"]==policy_digest()
        and e["run"]==os.environ.get("GITHUB_RUN_ID") and e["attempt"]==os.environ.get("GITHUB_RUN_ATTEMPT"),"MSM artifact epoch differs")
    return r

def proof(folder,row):
    verify(folder);require(load(folder/"TARGET_RESULT.json")==row,"target result differs")
    if row["status"]!="QUALIFIED_EXACT_PROPOSITION":return None
    q=folder/row["qualification_path"]
    require(q.resolve().is_relative_to(folder.resolve()),"qualification path escape")
    verify(q);r=load(q/"QUALIFICATION.json");require(r==row["qualified"] and r["alternate_kernel"]=="PASS","qualification wrapper differs")
    p=load(folder/"FROZEN_PLAN.json");require(digest(p["frozen"])==p["freeze_sha256"]==r["freeze_sha256"],"freeze mismatch")
    body=(q/"producer/REQUEST.lean").read_text(encoding="utf-8")
    a,m=stock_receipt(q/"producer",body)
    for f in ("independent","fresh-stock"):
        b,n=stock_receipt(q/f,body);require(a==b and m==n,"independent stock replay differs")
    require(digest(a)==r["compiler_result_sha256"] and digest(sorted(m-{"OpicaAttempt.result"}))==r["membership_sha256"],"actual proof closure differs")
    require(all(sha(q/f/"STOCK_REPLAY.json")==x for f,x in r["proof_receipts"].items()) and sha(q/"comparator.log")==r["alternate_log_sha256"],"qualification hashes differ")
    check_log(q/"comparator.log")
    return {"target":row["id"],"epoch":p["frozen"]["epoch"],"type_sha256":r["type_sha256"],"proof_sha256":r["proof_sha256"],
            "scope":r["proof_scope"],"closure":r["closure"],"receipt_sha256":sha(q/"QUALIFICATION.json"),
            "authority":"RAW_RECEIPTS_RECONCILED_NOT_PROJECT_ADMISSION"}

def complete_search(r):
    # A bounded, fully enumerated negative is legitimate; exhaustion or rejected
    # candidates without typed classification are not a completed search.
    return r["status"]=="NO_MATCH_BOUNDED" and r.get("bounded_menu_complete") is True or (
       r["status"]=="QUALIFIED_EXACT_PROPOSITION" and r.get("bounded_menu_complete") is True
       and all(x["status"]=="QUALIFIED_EXACT_PROPOSITION" for x in r.get("attempts",[])))

def collect(root,out):
    out=safe_output(out);gates={k:{"status":"OPEN"} for k in read("ACCEPTANCE.json")["required"]}
    errors=[];target_rows={};cells={};bench={};proofs=[];waves=[];contacts=None;corpus=None
    def accept(k,evidence):gates[k]={"status":"PASS","authority":"EXACT_SCOPE_ONLY","evidence":evidence}
    check_contract();accept("MSM_SCOPE","sealed source contract")
    for folder in sorted(root.iterdir()) if root.is_dir() else []:
        if not folder.is_dir():continue
        try:
            if (folder/"MSM_LANE.json").is_file():
                q=checked(folder,"MSM_LANE.json")
                for r in q["records"]:
                    require(r["id"] not in target_rows,"duplicate target")
                    tdir=folder/"targets"/r["id"]
                    if tdir.is_dir():
                        p=proof(tdir,r)
                        if p:proofs.append(p)
                    else:require(r["status"]!="QUALIFIED_EXACT_PROPOSITION","qualified proof artifact absent")
                    target_rows[r["id"]]=r
            elif (folder/"MSM_ABLATION_PARTITION.json").is_file():
                q=checked(folder,"MSM_ABLATION_PARTITION.json")
                for r in q["records"]:
                    cid=r["cell"]["id"];require(cid not in cells,"duplicate cell")
                    if (folder/cid).is_dir():
                        p=proof(folder/cid,r["result"])
                        if p:proofs.append(p)
                    else:require(r["result"]["status"]!="QUALIFIED_EXACT_PROPOSITION","ablation proof missing")
                    cells[cid]=r
            elif (folder/"MSM_BENCHMARK_PARTITION.json").is_file():
                q=checked(folder,"MSM_BENCHMARK_PARTITION.json")
                for r in q["records"]:
                    k=(r["target"],r["system"],r["cache"],r["rep"]);require(k not in bench,"duplicate trial");bench[k]=r
            elif (folder/"MSM_PROVIDER_EXCHANGE.json").is_file():waves.append(checked(folder,"MSM_PROVIDER_EXCHANGE.json"))
            elif (folder/"MSM_MINIMAL_SUFFICIENT_INTERFACES.json").is_file():contacts=checked(folder,"MSM_MINIMAL_SUFFICIENT_INTERFACES.json")
            elif (folder/"MSM_CORPUS.json").is_file():
                verify(folder);corpus=load(folder/"MSM_CORPUS.json")
                require(all(corpus[k]==v for k,v in identity().items()) and corpus["policy_sha256"]==policy_digest(),"corpus source differs")
            elif (folder/"MSM_GRAPH_RECEIPT.json").is_file():
                verify(folder);r=checked(folder,"MSM_GRAPH_RECEIPT.json")
                require(r["status"]=="PASS_INDEPENDENT_JOIN" and len(r["definition_exports"])==2 and
                        set(r["types"])=={x["root"] for x in targets()},"independent definition denominator differs")
                accept("MSM_S1_TYPES",sha(folder/"MSM_GRAPH_RECEIPT.json"))
        except (ValueError,OSError,KeyError,TypeError,RuntimeError) as exc:errors.append({"artifact":folder.name,"reason":str(exc)[:1500]})
    wanted={r["id"]:r for r in targets()};require(set(target_rows)<=set(wanted),"unreviewed target")
    results=[target_rows.get(k,{"id":k,"status":"NOT_EXECUTED_OR_ARTIFACT_MISSING"}) for k in wanted]
    s1=read("TARGETS.json")["mandatory_s1"]
    if all(k in target_rows and complete_search(target_rows[k]) for k in s1):
        accept("MSM_S1_CAMPAIGN","complete bounded execution of five separate goals")
    if corpus and corpus["complete"]:accept("MSM_CORPUS","all required source bytes indexed")
    cell_policy={x["id"]:x for x in read("ABLATION_POLICY.json")["cells"]}
    require(set(cells)<=set(cell_policy),"unreviewed cell")
    for cid,r in cells.items():require(r["cell"]==cell_policy[cid],"cell policy differs")
    ab=[cells.get(k,{"cell":v,"result":{"id":k,"status":"NOT_EXECUTED_OR_ARTIFACT_MISSING"}}) for k,v in cell_policy.items()]
    if all(r.get("comparison")=="EXACT_CURRENT_REFERENCE" and (complete_search(r["result"]) or r["result"]["status"]=="INFEASIBLE_TYPE_FLOOR") for r in ab):
        accept("MSM_ABLATION","all comparable bounded cells resolved")
    require(set(bench)<=set(trial_keys()),"unreviewed benchmark trial")
    trials=[bench.get(k,{"target":k[0],"system":k[1],"cache":k[2],"rep":k[3],"status":"NOT_EXECUTED_OR_ARTIFACT_MISSING"}) for k in trial_keys()]
    # Do not infer metrics, historical equivalence or dominance from missing measurements.
    pareto={"records":proofs,"dominance":"NOT_ASSERTED_UNTIL_COMPLETE_SAME_TYPE_EPOCH_METRICS","claims":OPEN}
    if errors:
        for k in gates:gates[k]={"status":"OPEN","reason":"artifact reconciliation errors"}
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
    write(out/"MSM_ENGINE_EXTRACTION_MANIFEST.json",{"qualified":proofs,"status":"SOURCE_AND_INTERFACE_REVIEW_REQUIRED","claims":OPEN})
    write(out/"MSM_FALSIFICATION_LEDGER.json",{"errors":errors,"status":"FULL_CONTROL_REPLAY_AND_SIGNED_REVIEW_REQUIRED","claims":OPEN})
    with (out/"MSM_WORK_LEDGER.jsonl").open("xb") as f:
        for r in results+ab+trials:f.write(canonical(r))
    with (out/"MSM_HISTORICAL_MATH_INVENTORY.jsonl").open("xb") as f:
        for r in read("HISTORICAL_LEADS.json")["leads"]:f.write(canonical(r))
    with (out/"MSM_SOURCE_CROSSWALK.jsonl").open("xb") as f:
        for r in read("ANCHORS.json")["repository"]:f.write(canonical(r))
    (out/"MSM_HANDOVER.md").write_text("# Minimum Sufficient Mathematics\n\n"
        +f"Exact research source: {identity()['head']}\n\n"
        +f"Observed target rows: {len(target_rows)}/{len(wanted)}; ablation cells: {len(cells)}/120; benchmark trials: {len(bench)}/{len(trials)}.\n\n"
        +f"Raw proof receipts reconciled: {len(proofs)}. Errors: {len(errors)}.\n\n"
        +"RH, C1 and Step 4 remain OPEN. A missing result is not mathematical impossibility.\n")
    seal(out)

def combine(base,msm,out):
    out=safe_output(out);errors=[];bg={};mg={}
    try:
        verify(base);b=load(base/"ROUND7_ACCEPTANCE.json");bg=b["gates"]
        require(set(bg)==set(load(Path(__file__).parent.parent/"opica_round7_unified_compression/ACCEPTANCE.json")["required"]),"base gate denominator differs")
        require(all(b["epoch"][k]==v for k,v in identity().items()),"base harvest head differs")
    except (ValueError,OSError,KeyError,TypeError) as exc:errors.append({"base":str(exc)})
    try:
        verify(msm);r=load(msm/"MSM_ACCEPTANCE.json");mg=r["gates"]
        require(set(mg)==set(read("ACCEPTANCE.json")["required"]) and all(r[k]==v for k,v in identity().items()),"MSM harvest differs")
    except (ValueError,OSError,KeyError,TypeError) as exc:errors.append({"msm":str(exc)})
    write(out/"COMBINED_ACCEPTANCE.json",{"schema":"OPICA_MSM_COMBINED_V1",**identity(),"expected_gates":28,
       "base_gates":bg,"msm_gates":mg,"errors":errors,"status":"OPEN","claims":OPEN,"manual_review_required":True,
       "base_harvest_sha256":sha(base/"TRANSPORT_MANIFEST.json") if (base/"TRANSPORT_MANIFEST.json").is_file() else None,
       "msm_harvest_sha256":sha(msm/"TRANSPORT_MANIFEST.json") if (msm/"TRANSPORT_MANIFEST.json").is_file() else None})
    seal(out)

if __name__=="__main__":
    a=argparse.ArgumentParser();s=a.add_subparsers(dest="mode",required=True)
    c=s.add_parser("collect");c.add_argument("root",type=Path);c.add_argument("out",type=Path)
    b=s.add_parser("combine")
    for n in ("base","msm","out"):b.add_argument(n,type=Path)
    x=a.parse_args()
    if x.mode=="collect":collect(x.root,x.out)
    else:combine(x.base,x.msm,x.out)
