"""Independent MSM execution evidence checks. Raw receipts retain exact authority."""
from __future__ import annotations
from .policy import read,OPEN
from .dispositions_v2 import complete_search,scoped_rejection,qualification_schedule
from .freeze import arithmetic_members
from .execution import audit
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

def verify_attempts(folder,row,graph=None,reference=None):
    if row.get("qualification_schedule") is not None or row.get("attempts") or complete_search(row):
        p=load(folder/"FROZEN_PLAN.json")
        schedule=qualification_schedule(p)
        require(load(folder/"QUALIFICATION_SCHEDULE.json")==schedule==row["qualification_schedule"]
                and row["retrieved_candidates"]==schedule["retrieved"]
                and row["planned_candidates"]==len(schedule["scheduled"])
                and [a["candidate"] for a in row.get("attempts",[])]==schedule["scheduled"],
                "qualification schedule or attempted candidate identities differ")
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
        path=(folder/a["path"]).resolve();require(path.is_relative_to(folder.resolve()),"attempt path escape")
        verify(path);q=load(path/"QUALIFICATION.json")
        require(digest(q)==a["receipt_sha256"] and q["candidate"]==a["candidate"]
                and q["freeze_sha256"]==p["freeze_sha256"] and q["status"]==a["status"],
                "attempt disposition or receipt differs")
        if q["status"]=="REJECTED_SCOPED_APPLICATION":
            body=(path/"producer/REQUEST.lean").read_text(encoding="utf-8")
            receipts={k:scoped_rejection(path/k,body) for k in ("producer","independent")}
            require(all(receipts.values()) and receipts==q["negative_receipts"]
                    and receipts["producer"]["diagnostic_sha256"]==receipts["independent"]["diagnostic_sha256"],
                    "negative compiler receipt not independently established")
        elif q["status"] in {"REJECTED_ARITHMETIC_OVER_CAP","QUALIFIED_EXACT_PROPOSITION"}:
            body=(path/"producer/REQUEST.lean").read_text(encoding="utf-8")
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
            if graph is not None:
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
    if row["status"]=="QUALIFIED_EXACT_PROPOSITION":
        require(any(a["status"]==row["status"] and a["path"]==row["qualification_path"]
                    and a["candidate"]==row["selected_candidate"] for a in row["attempts"]),"selected proof not in attempt inventory")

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
