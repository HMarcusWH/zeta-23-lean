"""Independent MSM execution evidence checks. Raw receipts retain exact authority."""
from __future__ import annotations
from .policy import read,OPEN
from .dispositions_v2 import complete_search,scoped_rejection,qualification_schedule
from .freeze import arithmetic_members
from .execution import audit,source
from ..opica_round7_unified_compression.common import load,require,digest,sha,rows
from ..opica_round7_unified_compression.transport import verify
from ..opica_round7_unified_compression.qualification_audit import stock_receipt
from ..opica_round7_unified_compression.alternate import check_log
from ..opica_composition.inventory import expression_hash

def verified_stock(folder,body,names):
    first,m=stock_receipt(folder/names[0],body)
    for name in names[1:]:
        a,n=stock_receipt(folder/name,body)
        require(a==first and m==n,"independent stock receipt differs")
    return first,m

def verify_attempts(folder,row,graph=None,reference=None,providers=()):
    if row.get("qualification_schedule") is not None or row.get("attempts") or complete_search(row):
        p=load(folder/"FROZEN_PLAN.json")
        require(graph is not None,"independent target graph unavailable")
        f=p["frozen"];spec=f["target"]
        statement=graph.target_statement(spec["declaration"],spec["target_kind"])
        require(statement and statement["type_sha256"]==spec["expected_type_hash"]
                and statement["type_expression"]==f["expected_expression"]
                and f["target_policy"]==row["target"] and spec["target_id"]==row["id"],
                "independent exact target identity differs")
        from .freeze import menu
        # Freeze again against the actual independent graph and provider
        # population. Retrieval's operational stop remains a separate receipt.
        ablation=f.get("ablation")
        if ablation and reference is not None and "pressure" not in reference:
            from ..opica_round7_unified_compression.provenance import first_donor_edges
            reference={**reference,"pressure":sorted({x["to"] for x in first_donor_edges(graph,reference["root"])})}
        frozen=menu(graph,f["epoch"],row["target"],providers,
                    ablation["cell"] if ablation else None,reference,f.get("projected_native_modules"))
        require(frozen=={k:v for k,v in p.items() if k not in
                         {"candidates","bounded_menu_complete","provenance","kernel_qualification","independent_replay_sha256"}},
                "independently frozen donor menu differs")
        schedule=qualification_schedule(p)
        require(load(folder/"QUALIFICATION_SCHEDULE.json")==schedule==row["qualification_schedule"]
                and row["retrieved_candidates"]==schedule["retrieved"]
                and row["planned_candidates"]==len(schedule["scheduled"])
                and [a["candidate"] for a in row.get("attempts",[])]==schedule["scheduled"],
                "qualification schedule or attempted candidate identities differ")
        from .checkpoint_v4 import verify_recovered
        verify_recovered(folder,row,p,schedule)
    if not row.get("attempts"):
        if complete_search(row):
            p=load(folder/"FROZEN_PLAN.json");f=p["frozen"]
            require(p["status"]=="FROZEN" and row["status"]=="NO_MATCH_BOUNDED" and
                    digest(f)==p["freeze_sha256"]==row["freeze_sha256"] and
                    p["bounded_menu_complete"] is True and not p["candidates"] and
                    p["independent_replay_sha256"]==digest({k:v for k,v in p.items() if k!="independent_replay_sha256"}),
                    "empty-search negative lacks independent bounded retrieval receipt")
        return
    p=load(folder/"FROZEN_PLAN.json");f=p["frozen"]
    require(digest(f)==p["freeze_sha256"]==row["freeze_sha256"],"attempt freeze differs")
    require(len(row["attempts"])==row["planned_candidates"] and row["bounded_menu_complete"]==p["bounded_menu_complete"]
            and p["independent_replay_sha256"]==digest({k:v for k,v in p.items() if k!="independent_replay_sha256"}),
            "attempt denominator or independent menu differs")
    seen=set()
    for a in row["attempts"]:
        cid=a["candidate"]["id"];require(cid not in seen,"duplicate candidate attempt");seen.add(cid)
        if a["status"]=="DEFERRED_CONFIGURED_BUDGET":
            require("path" not in a,"deferred attempt has proof path")
            continue
        q=verify_candidate(folder,a,p,graph,reference,providers)
        from .checkpoint_v8 import verify_origin
        verify_origin(folder,a,p,q,providers)
    if row["status"]=="QUALIFIED_EXACT_PROPOSITION":
        require(any(a["status"]==row["status"] and a["path"]==row["qualification_path"]
                    and a["candidate"]==row["selected_candidate"] for a in row["attempts"]),"selected proof not in attempt inventory")

def verify_candidate(folder,a,p,graph,reference=None,providers=()):
    """Reparse one exact scheduled candidate, including all raw proof receipts."""
    f=p["frozen"]
    path=(folder/a["path"]).resolve();require(path.is_relative_to(folder.resolve()),"attempt path escape")
    verify(path);q=load(path/"QUALIFICATION.json")
    require(digest(q)==a["receipt_sha256"] and q["candidate"]==a["candidate"]
            and q["freeze_sha256"]==p["freeze_sha256"] and q["status"]==a["status"],
            "attempt disposition or receipt differs")
    if q["status"]=="REJECTED_SCOPED_APPLICATION":
        body=source(f,a["candidate"],providers)
        receipts={k:scoped_rejection(path/k,body) for k in ("producer","independent")}
        require(all(receipts.values()) and receipts==q["negative_receipts"]
                and receipts["producer"]["diagnostic_sha256"]==receipts["independent"]["diagnostic_sha256"],
                "negative compiler receipt not independently established")
    elif q["status"] in {"REJECTED_ARITHMETIC_OVER_CAP","QUALIFIED_EXACT_PROPOSITION"}:
        body=source(f,a["candidate"],providers)
        accepted=q["status"]=="QUALIFIED_EXACT_PROPOSITION"
        names=("producer","independent","fresh-stock") if accepted else ("producer","independent")
        first,m=verified_stock(path,body,names)
        require(digest(first)==q["compiler_result_sha256"]
                and digest(sorted(m-{"OpicaAttempt.result"}))==q["membership_sha256"]
                and set(q["proof_receipts"])==set(names)
                and all(sha(path/k/"STOCK_REPLAY.json")==v for k,v in q["proof_receipts"].items()),
                "actual attempt receipt differs")
        require(expression_hash(first["type_expression"])==f["target"]["expected_type_hash"],
                "actual attempt type differs")
        require(graph is not None,"independent proof graph unavailable")
        comp=audit(graph,first,m,f,reference,check_cap=False)
        require(comp==q["closure"],"independently computed proof closure differs")
        if accepted:
            require(q["alternate_kernel"]=="PASS" and sha(path/"comparator.log")==q["alternate_log_sha256"],
                    "nonselected proof alternate receipt differs")
            check_log(path/"comparator.log")
            if f.get("ablation"):
                require(graph is not None and comp["arithmetic_count"]<=f["ablation"]["cap"],"accepted proof exceeds arithmetic cap")
            if f["epoch"].get("projection_source_digest"):
                require(graph is not None,"projected proof graph absent")
                exp=path/"projection-export";pr=load(exp/"PROJECTION_REPLAY.json")
                require(pr["status"]=="PASS_ACTUAL_PROJECTED_GRAPH_REPLAY"
                        and pr["membership_sha256"]==digest(sorted(m)),"projected compiler receipt differs")
                actual=set()
                from ..opica_round7_unified_compression.common import canonical
                for item in rows(exp/"edges.jsonl"):
                    name=item["name"];require(name not in actual,"duplicate projected dependency");actual.add(name)
                    if name=="OpicaAttempt.result":continue
                    old=graph.db.execute("SELECT raw FROM node WHERE name=?",(name,)).fetchone()
                    require(old and old[0]==canonical(item),"projected proof dependency identity differs")
                require(actual==m,"projected proof membership differs")
        else:
            require(graph is not None and f["ablation"] and q["arithmetic_cap"]==f["ablation"]["cap"]
                    and comp["arithmetic_count"]>q["arithmetic_cap"],"arithmetic rejection lacks exact closure evidence")
    return q

def verify_lane_provider(folder,row,graph,providers,*,provider_work=None):
    """Admit only named proofs with rederived recipes, raw replays and exact compiler graph."""
    import tempfile
    from pathlib import Path
    from ..opica_round7_unified_compression.compiler_export import parse_log
    from ..opica_round7_unified_compression.named_replay import check_named_replay
    f=load(folder/"FROZEN_PLAN.json")["frozen"];p=row["provider"];q=row["qualified"]
    require(row["status"]=="QUALIFIED_EXACT_PROPOSITION" and q["alternate_kernel"]=="PASS"
            and not f["target_policy"].get("calibration")
            and (not f["target_policy"].get("terminal_candidate") or row["id"]=="s1-conditional-closure"),
            "unqualified lane provider")
    candidate=row["selected_candidate"]
    pid=digest({"epoch":f["epoch"],"target":row["id"],"candidate":candidate,"proof":q["proof_sha256"]})
    module="R8Provider_"+pid[:32];decl=module+".result"
    work=provider_work if provider_work is not None else folder/"provider";verify(work)
    require(load(work/"PROVIDER.json")==p and p["id"]==pid and p["module"]==module
            and p["declaration"]==decl and p["status"]=="QUALIFIED_MATERIALIZED"
            and p["target"]==row["id"] and p["epoch"]==f["epoch"] and p["frozen"]==f
            and p["candidate"]==candidate and p["receipt_sha256"]==digest(q)
            and all(p[k]==q[k] for k in ("type_sha256","proof_sha256","membership_sha256"))
            and p["calibration"]==f["target_policy"].get("calibration",False)
            and p["terminal_candidate"]==f["target_policy"].get("terminal_candidate",False)
            and p["claims"]==OPEN,"named provider identity differs")
    prior={r["declaration"]:r for r in providers}
    require(decl not in prior and graph.origin(decl) is None and type(p["generation"]) is int and p["generation"]>0,
            "duplicate or invalid provider")
    body=source(f,candidate,providers,result_name=decl)
    a,mem=stock_receipt(work/"producer",body,module)
    b,n=stock_receipt(work/"independent",body,module)
    require(a==b and mem==n and digest(sorted(mem-{decl}))==q["membership_sha256"],"named proof membership differs")
    parents=sorted(x for x in mem-{decl} if x.startswith("R8Provider_"))
    require(parents==p["parents"] and set(parents)<=prior.keys()
            and all(prior[x]["generation"]<p["generation"] for x in parents),"provider ancestry differs")
    transport=check_named_replay(a,decl,q["compiler_result_sha256"],q["proof_sha256"],q["type_sha256"])
    require(transport==p["named_replay_transport"]==load(work/"NAMED_REPLAY_TRANSPORT.json"),
            "named provider transport differs")
    request=work/(module+".lean")
    require(request.read_text(encoding="utf-8")==source(f,candidate,providers,result_name=decl,write_members=False)
            and sha(request)==p["source_sha256"],"named provider source differs")
    exp=work/"export"
    with tempfile.TemporaryDirectory(prefix="msm-independent-provider-") as tmp:
        parsed=parse_log(exp/"compiler.log",Path(tmp),[(decl,module)],True)
        require(parsed["type_failures"]==0 and parsed["uninspectable_values"]==0
                and all(sha(exp/name)==value for name,value in parsed["products"].items()),
                "independently reparsed named export differs")
        graph.add_edges(Path(tmp)/"edges.jsonl");graph.add_types(Path(tmp)/"types.jsonl");graph.add_failures(Path(tmp)/"type-failures.jsonl")
    require(graph.closure(decl)==mem and graph.check_closed(mem)
            and graph.statement(decl)["type_sha256"]==q["type_sha256"],"named provider graph differs")
    return p

def reference_measure(graph):
    root=read("ABLATION_POLICY.json")["reference_root"]
    members=graph.closure(root);a=arithmetic_members(graph,members)
    require(a and graph.check_closed(members),"missing complete arithmetic reference")
    statement=graph.target_statement(root,"type");require(statement,"missing D3 type")
    return {"root":root,"count":len(a),"sha256":digest(sorted(a)),"closure_count":len(members),
            "closure_sha256":digest(sorted(members)),"reference_type_sha256":statement["type_sha256"],"members":a}

def cell_disposition(folder,row,graph,reference):
    from .ablation import cell_target
    cell=row["cell"];result=row["result"];target=cell_target(cell)
    statement=graph.target_statement(target["root"],target["kind"]);require(statement,"ablation target missing")
    same_type=statement["type_sha256"]==reference["reference_type_sha256"]
    expected=("PROJECTED_D3_BUDGET_ONLY" if cell["scope"]!="CURRENT_COMBINED" else
              "EXACT_CURRENT_REFERENCE" if same_type else "CURRENT_D3_BUDGET_ONLY")
    require(row.get("comparison")==expected and row.get("cross_epoch_compression") is False
            and row.get("same_type")==same_type and row.get("target_type_sha256")==statement["type_sha256"]
            and row.get("reference_type_sha256")==reference["reference_type_sha256"]
            and row.get("reference_sha256")==reference["sha256"],"ablation comparison or reference differs")
    if cell["scope"]!="CURRENT_COMBINED":
        pr=load(folder/"projection/PROJECTION.json")
        require(pr["scope"]==cell["scope"] and pr["effective_source_digest"]==row["projection_source_digest"]
                and pr["comparison"]=="NONCOMPARABLE_UNTIL_EXACT_PROJECTED_REFERENCE_OR_REVIEWED_TRANSPORT",
                "projected reference provenance differs")
        if (folder/cell["id"]/"FROZEN_PLAN.json").is_file() and result["status"]!="INFEASIBLE_TYPE_FLOOR":
            p=load(folder/cell["id"]/"FROZEN_PLAN.json")
            if p.get("status")=="FROZEN":
                require(p["frozen"]["projected_native_modules"]==pr["allowed_modules"]
                        and p["frozen"]["epoch"]["projection_source_digest"]==pr["effective_source_digest"],
                        "projected frozen scope differs")
    else:
        require(row.get("projection_source_digest") is None,"current cell has projection identity")
    if result["status"]=="INFEASIBLE_TYPE_FLOOR":
        floor=graph.closure_many(statement["type_constants"] if target["kind"]=="value" else graph.type_constants(target["root"]))
        require(graph.check_closed(floor),"type floor incomplete")
        cap=len(reference["members"])*cell["cap"]["numerator"]//cell["cap"]["denominator"]
        f=load(folder/cell["id"]/"FROZEN_PLAN.json")
        require(f["status"]=="INFEASIBLE_TYPE_FLOOR" and f["cap"]==cap
                and f["reference_sha256"]==reference["sha256"]
                and f["type_floor"]==len(arithmetic_members(graph,floor))>cap,"infeasible floor not independently established")
        return True
    return complete_search(result)
