"""Independent consumption of actual stock/alternate artifacts, not wrapper status."""
from __future__ import annotations
from pathlib import Path
from .common import HERE, load, loads, sha, digest, require, write
from .transport import verify, verify_first_generation, verify_recursive, graph_fingerprint
from .journal_adapter import verify_execution
from .dependency_graph import Graph
from .research_controller import source, full_closure, read_members
from ..opica_composition.inventory import expression_hash
from ..opica_composition.canonical import digest as plan_digest

STOCK={"STOCK_REPLAY_COMPRESSED_CANDIDATE","STOCK_REPLAY_NO_COMPRESSION",
       "STOCK_REPLAY_NEW_CONDITIONAL","STOCK_REPLAY_NEW_PROPOSITION","STOCK_REPLAY_ALTERNATIVE_TERMINAL"}
PASS={"PROVED_COMPRESSED","PROVED_NO_COMPRESSION","PROVED_NEW_CONDITIONAL",
      "PROVED_NEW_PROPOSITION","PROVED_ALTERNATIVE_TERMINAL_CANDIDATE"}

def key(row):
    return (row["target"],row["candidate"])

def proof_key(row):
    return (row["target"],row["type_expression_sha256"],row["proof_expression_sha256"],
            row["closure"]["candidate_membership_sha256"])

def stock_receipt(work,body,module="OpicaAttempt"):
    r=load(work/"STOCK_REPLAY.json");native=r["worker"]
    request=work/"REQUEST.lean";raw=body.encode("utf-8")
    require(request.read_bytes()==raw and r["request_sha256"]==sha(request),"fresh proof request differs")
    require(r["status"]=="STOCK_KERNEL_PASS" and native["capability"]=="LINUX_ISOLATED"
            and native["resource_scope"]["mode"]=="LINUX_CGROUP_V2_TMPFS","fresh stock isolation or verdict differs")
    output=work/"native"
    require((output/(module+".olean")).is_file() and (output/(module+".lean")).read_bytes()==raw,
            "fresh proof source/object missing")
    result=[]
    with (output/(module+".lean.log")).open("rb") as stream:
        for line in stream:
            if line.startswith(b"R7_CANDIDATE\t"):result.append(loads(line.split(b"\t",1)[1]))
    require(result==[r["compiler_result"]],"fresh compiler result differs")
    return result[0],read_members(output)

def actual_verdict(graph,stock,verdict,plan,work):
    """Reconstruct exact request, verify raw checker markers and expanded graph closure."""
    from .alternate import check_log
    frozen=plan["frozen"]
    require(key(stock)==key(verdict) and stock["status"] in STOCK and verdict["status"] in PASS
            and verdict["alternate_kernel"]=="PASS" and verdict["fresh_stock_identity"]=="PASS_EXACT"
            and stock["producer_status"]==stock["independent_status"]=="STOCK_KERNEL_PASS",
            "qualification lacks independent kernel evidence")
    require(plan["id"]==stock["target"] and digest(frozen)==plan["freeze_sha256"]==stock["freeze_sha256"]==verdict["freeze_sha256"],
            "qualification freeze differs")
    require(stock["candidate"]==plan_digest(stock["plan"],domain="OPICA_BOUNDED_COMPOSITION_PLAN_V1"),
            "candidate plan digest differs")
    for k in ("plan","closure","compiler_result_sha256","proof_expression_sha256","type_expression_sha256"):
        require(stock[k]==verdict[k],"qualification differs: "+k)
    require(load(work/"verdict.json")==verdict,"raw verdict differs")
    result,mem=stock_receipt(work/"fresh-stock",source(frozen,stock["plan"]))
    require(digest(result)==stock["compiler_result_sha256"] and
            expression_hash(result["proof_expression"])==stock["proof_expression_sha256"] and
            expression_hash(result["type_expression"])==stock["type_expression_sha256"],
            "actual fresh proof/type hash differs")
    comparison=full_closure(graph,result,frozen,mem)
    require({k:v for k,v in comparison.items() if k not in {"removed","added"}}==stock["closure"],
            "fresh proof closure differs against full graph")
    require(verdict["accepted_compression"]==comparison["strict_reduction"],"compression disposition differs")
    check_log(work/"comparator.log")
    return {"target":stock["target"],"candidate":stock["candidate"],"verdict_sha256":digest(verdict),
            "proof_identity":list(proof_key(verdict)),"fresh_receipt_sha256":sha(work/"fresh-stock/STOCK_REPLAY.json"),
            "comparator_log_sha256":sha(work/"comparator.log"),
            "compiler_seeds":{k:result[k] for k in ("type_refs","value_refs","structural_refs")},"closure":comparison}

def groups(directory):
    if directory is None or not directory.is_dir():return []
    if (directory/"ALTERNATE_RESULTS.json").is_file():return [directory]
    return [p/"r7-alternate" if (p/"r7-alternate").is_dir() else p for p in sorted(directory.iterdir()) if p.is_dir()]

def reconcile(products,executions,alternate_dirs,full_products=None,*,specialized=False):
    """Account for each observed stock candidate, retain only individually verified passes."""
    verify(products);epoch=load(products/"EPOCH_MANIFEST.json")
    full=full_products or products
    if full!=products:
        verify(full);require(load(full/"EPOCH_MANIFEST.json")==epoch,"early/full compiler epoch differs")
    plans={r["id"]:r for r in load(products/"CAMPAIGN_RESULTS.json")}
    stocks={};lanes=set();errors=[];verdicts={};verified=[];recursions=[]
    for folder in sorted(executions.iterdir()) if executions is not None and executions.is_dir() else []:
        try:
            r=verify_execution(folder,epoch)
            require(r["lane"] in plans and r["lane"] not in lanes,"duplicate or unexpected execution lane")
            lanes.add(r["lane"])
            for x in r["outcomes"]:
                if x["status"] not in STOCK:continue
                require(key(x) not in stocks,"duplicate stock candidate")
                stocks[key(x)]=x
        except (ValueError,OSError,KeyError,TypeError) as exc:errors.append({"artifact":folder.name,"reason":str(exc)[:1200]})
    graph=Graph(full/"graph.sqlite",existing=True)
    try:
        require(graph_fingerprint(graph)==load(full/"GRAPH_FINGERPRINT.json")["sha256"],"qualification full graph differs")
        for path in alternate_dirs:
            try:
                verify_first_generation(path);a=load(path/"ALTERNATE_RESULTS.json")
                require(a["schema"]=="OPICA_R7_ALTERNATE_RESULTS_V1" and a["epoch"]==epoch and a["RH"]=="OPEN","alternate receipt source differs")
                raw={}
                for work in sorted(path.glob("candidate-*")):
                    if (work/"verdict.json").is_file():
                        x=load(work/"verdict.json");require(key(x) not in raw,"duplicate raw candidate")
                        raw[key(x)]=work
                for q in a["results"]:
                    k=key(q)
                    try:
                        require(k in stocks and k not in verdicts and q["target"] in a["assigned_targets"],"alternate candidate denominator differs")
                        stock=stocks[k]
                        for name in ("plan","closure","freeze_sha256","compiler_result_sha256","proof_expression_sha256","type_expression_sha256"):
                            require(q[name]==stock[name],"alternate/stock receipt differs: "+name)
                        verdicts[k]=q
                        if q.get("alternate_kernel")=="PASS":
                            require(k in raw,"qualified verdict missing raw evidence")
                            receipt=actual_verdict(graph,stock,q,plans[q["target"]],raw[k])
                            verified.append({"record":q,"receipt":receipt,"artifact":path.name})
                    except (ValueError,OSError,KeyError,TypeError) as exc:errors.append({"candidate":list(k),"reason":str(exc)[:1200]})
                if specialized:
                    try:
                        recursions.extend(audit_specialized(graph,plans,path,a,{key(v["record"]) for v in verified}))
                    except (ValueError,OSError,KeyError,TypeError) as exc:errors.append({"artifact":path.name,"stage":"specialized-recursion","reason":str(exc)[:1200]})
            except (ValueError,OSError,KeyError,TypeError) as exc:errors.append({"artifact":path.name,"reason":str(exc)[:1200]})
    finally:graph.db.close()
    qualified={key(r["record"]) for r in verified}
    dispositions=[]
    for k in sorted(stocks):
        q=verdicts.get(k)
        status=("QUALIFIED" if k in qualified else "DEFERRED_CONFIGURED_BUDGET" if q and q.get("alternate_kernel")=="NOT_RUN_BUDGET"
                else "REJECTED_OR_BLOCKED" if q else "MISSING_ALTERNATE_RECEIPT")
        dispositions.append({"target":k[0],"candidate":k[1],"status":status,
                             "stock_sha256":digest(stocks[k]),"alternate_sha256":digest(q) if q else None})
    return {"schema":"OPICA_R10_QUALIFICATION_AUDIT_V1","epoch":epoch,"expected_lanes":sorted(plans),
            "received_lanes":sorted(lanes),"records":verified,"dispositions":dispositions,"specialized":recursions,"errors":errors,
            "complete":lanes==set(plans) and not errors and all(x["status"]=="QUALIFIED" for x in dispositions),
            "authority":"EXACT_ARTIFACT_RECONCILIATION_ONLY","RH":"OPEN"}

def audit_specialized(graph,plans,path,alternate,verified):
    from .recursive_provider import source as recomposition_source
    from .alternate import check_log
    r=verify_recursive(path);require(r["epoch"]==alternate["epoch"],"recursive epoch differs")
    initial={(q["target"],q["candidate"]):q for q in alternate["results"] if q.get("alternate_kernel")=="PASS"}
    raw={}
    for work in sorted((path/"generations").glob("generation-*")):
        if (work/"result.json").is_file():
            q=load(work/"result.json");require(q["candidate"] not in raw,"duplicate recursive work")
            raw[q["candidate"]]=work
    require(len(raw)==len(r["records"])==r["attempted"],"recursive attempt denominator differs")
    accepted={};out=[]
    for q in sorted(r["records"],key=lambda x:(x["generation"],x["candidate"])):
        work=raw[q["candidate"]];require(load(work/"result.json")==q,"recursive result bytes differ")
        parent_key=(q["provider_target"],q["provider_candidate"])
        provider=initial[parent_key]
        require(parent_key in verified and digest(provider)==q["provider_receipt_sha256"] and q["epoch"]==r["epoch"],"recursive initial proof identity differs")
        if q["generation"]>1:
            parent=accepted.get(q.get("qualified_parent_sha256"))
            require(parent is not None and parent["generation"]+1==q["generation"]
                    and q["path"][:len(parent["path"])]==parent["path"]
                    and q["provider_receipt_sha256"]==parent["provider_receipt_sha256"],"recursive ancestor differs")
        if q.get("alternate_kernel")!="PASS":continue
        f=plans[q["target"]]["frozen"]
        require(q["target_freeze_sha256"]==digest(f),"recursive destination freeze differs")
        _,body,denied=recomposition_source(graph,plans[q["provider_target"]]["frozen"],f,q["plan"],q["path"],write_members=True)
        a,m=stock_receipt(work/"stock-first",body);b,n=stock_receipt(work/"stock-independent",body)
        require(a==b and m==n and not m.intersection(denied) and digest(a)==q["compiler_receipt_sha256"],
                "recursive fresh proof replay differs")
        comp=full_closure(graph,a,f,m)
        require(comp==q["closure"] and comp["strict_reduction"] and q["independent_stock_replay"] is True,
                "recursive expanded membership differs")
        check_log(work/"comparator.log");accepted[digest(q)]=q
        out.append({"record":q,"record_sha256":digest(q),"closure":comp,"compiler_receipt_sha256":digest(a),
                    "compiler_seeds":{k:a[k] for k in ("type_refs","value_refs","structural_refs")},
                    "comparator_log_sha256":sha(work/"comparator.log")})
    return out

def combine(primary,early):
    """Deduplicate identical proof identities, preserve distinct proofs and both origins."""
    by={}
    for scope,a in (("primary",primary),("early",early)):
        for v in a.get("records",[]):
            r=v["record"];k=proof_key(r)
            if k not in by:by[k]={"record":r,"receipt":v["receipt"],"origins":[]}
            by[k]["origins"].append({"scope":scope,"target":r["target"],"candidate":r["candidate"],
                                     "receipt_sha256":v["receipt"]["verdict_sha256"]})
    return [by[k] for k in sorted(by)]
