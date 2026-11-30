"""Immutable registry of real independently qualified proof recipes.

Qualification receipts, rather than arbitrary compiled objects, authorize
fresh reconstruction. Terminal RH candidates are never admitted as donors.
All parents and every expanded body dependency remain visible.
"""
from __future__ import annotations
import os
import re
from .common import HERE,AXIOMS,load,require,digest,sha
from .transport import verify,verify_first_generation
from .journal_adapter import verify_execution
from ..opica_composition.canonical import digest as plan_digest
from ..opica_composition.proposals import used_constant_ids,validate_plan
from ..opica_composition.contracts import TargetSpec,SearchBudget

QUALIFIED={"PROVED_COMPRESSED","PROVED_NO_COMPRESSION","PROVED_NEW_CONDITIONAL","PROVED_NEW_PROPOSITION"}
def proposition_modules():
    policy=load(HERE/"TARGETS.json")
    if os.environ.get("R7_CANARY")=="1":
        return {**policy["proposition_modules"],**load(HERE/"CANARY_TARGETS.json").get("proposition_modules",{})}
    return policy["proposition_modules"]

def eligible(stock,verdict,plan,epoch):
    f=plan["frozen"];t=TargetSpec.from_dict(f["target"])
    require(verdict["status"] in QUALIFIED and verdict["alternate_kernel"]=="PASS" and verdict["fresh_stock_identity"]=="PASS_EXACT","provider not independently qualified")
    require(not f["target_policy"].get("terminal_candidate"),"terminal provider forbidden")
    require(stock["status"].startswith("STOCK_REPLAY_") and stock["producer_status"]=="STOCK_KERNEL_PASS" and stock["independent_status"]=="STOCK_KERNEL_PASS","provider lacks stock replays")
    require(stock["target"]==verdict["target"]==plan["id"] and stock["candidate"]==verdict["candidate"],"provider receipt target differs")
    require(f["epoch"]==epoch and digest(f)==plan["freeze_sha256"]==stock["freeze_sha256"]==verdict["freeze_sha256"],"provider freeze differs")
    for key in ("plan","closure","proof_expression_sha256","type_expression_sha256","compiler_result_sha256"):
        require(stock[key]==verdict[key],"provider stock/alternate identity differs: "+key)
    require(stock["type_expression_sha256"]==t.expected_type_hash and
            stock["candidate"]==plan_digest(stock["plan"],domain="OPICA_BOUNDED_COMPOSITION_PLAN_V1"),"provider proof plan identity differs")
    validate_plan(stock["plan"],SearchBudget.from_dict(f["budget"]))
    require(set(used_constant_ids(stock["plan"]))<=set(t.allowed_constants),"provider escaped frozen menu")
    require(set(t.allowed_axioms)<=AXIOMS,"provider unapproved axiom policy")
    return {"epoch":epoch,"origin_target":plan["id"],"candidate":stock["candidate"],"frozen":f,
        "plan":stock["plan"],"freeze_sha256":digest(f),"qualification_sha256":digest(verdict),
        "stock_sha256":digest(stock),"proof_expression_sha256":stock["proof_expression_sha256"],
        "type_sha256":stock["type_expression_sha256"],"compiler_result_sha256":stock["compiler_result_sha256"],
        "membership_sha256":stock["closure"]["candidate_membership_sha256"]}

def candidates(products,executions,alternate_dirs,full_products=None):
    from .alternate import check_log
    verify(products);epoch=load(products/"EPOCH_MANIFEST.json")
    from .qualification_audit import reconcile
    audit=reconcile(products,executions,alternate_dirs,full_products)
    verified={(r["record"]["target"],r["record"]["candidate"]):r["record"] for r in audit["records"]}
    plans={p["id"]:p for p in load(products/"CAMPAIGN_RESULTS.json") if "frozen" in p}
    stocks={};rejected=list(audit["errors"]);records={}
    for folder in sorted(executions.iterdir()) if executions.is_dir() else []:
        try:
            ex=verify_execution(folder,epoch)
            for row in ex["outcomes"]:
                if not row["status"].startswith("STOCK_REPLAY_"):continue
                key=(row["target"],row["candidate"])
                require(key not in stocks,"duplicate stock provider receipt")
                stocks[key]=row
        except (ValueError,OSError,KeyError,TypeError) as exc:rejected.append({"artifact":folder.name,"reason":str(exc)[:1000]})
    for path in alternate_dirs:
        path=path/"r7-alternate" if (path/"r7-alternate").is_dir() else path
        try:
            verify_first_generation(path);a=load(path/"ALTERNATE_RESULTS.json")
            require(a["epoch"]==epoch,"provider alternate epoch differs")
            raw={}
            for folder in path.glob("candidate-*"):
                if (folder/"verdict.json").is_file():
                    row=load(folder/"verdict.json");key=(row["target"],row["candidate"])
                    require(key not in raw,"duplicate candidate verdict file");raw[key]=(row,folder)
            for row in a["results"]:
                if row["status"] not in QUALIFIED or row.get("alternate_kernel")!="PASS":continue
                key=(row["target"],row["candidate"])
                try:
                    require(key not in records and key in raw and raw[key][0]==row and verified.get(key)==row,
                            "provider alternate verdict lacks independent raw replay")
                    check_log(raw[key][1]/"comparator.log")
                    require((raw[key][1]/"fresh-stock/STOCK_REPLAY.json").is_file(),"missing alternate fresh stock")
                    recipe=eligible(stocks[key],row,plans[row["target"]],epoch)
                    fresh=load(raw[key][1]/"fresh-stock/STOCK_REPLAY.json")
                    require(fresh["status"]=="STOCK_KERNEL_PASS" and digest(fresh["compiler_result"])==recipe["compiler_result_sha256"],"alternate fresh proof differs")
                    records[key]=recipe
                except (ValueError,OSError,KeyError,TypeError) as exc:rejected.append({"candidate":key[1],"target":key[0],"reason":str(exc)[:1000]})
        except (ValueError,OSError,KeyError,TypeError) as exc:rejected.append({"artifact":str(path.name),"reason":str(exc)[:1000]})
    return sorted(records.values(),key=lambda r:(r["frozen"]["target"]["target_kind"]!="value",r["origin_target"],r["candidate"])),rejected

def provider_identity(recipe):
    return digest({"epoch":recipe["epoch"],"target":recipe["origin_target"],"candidate":recipe["candidate"],
        "freeze":recipe["freeze_sha256"],"proof":recipe["proof_expression_sha256"]})

def verify_inventory(graph,epoch,records):
    require(type(epoch.get("generation")) is int and epoch["generation"]>0 and
            epoch.get("provider_registry_sha256")==digest(list(records)),"provider registry/epoch mismatch")
    if getattr(graph,"_verified_provider_registry",None)==epoch["provider_registry_sha256"]:return
    by={r["declaration"]:r for r in records}
    require(len(by)==len(records),"duplicate provider")
    for r in records:
        pid=provider_identity(r["recipe"]);module="R8Provider_"+pid[:32];decl=module+".result"
        require(r["id"]==pid and r["module"]==module and r["declaration"]==decl and r["status"]=="QUALIFIED_MATERIALIZED",
                "provider identity or authority differs")
        require(0<r["generation"]<=epoch["generation"] and r["recipe"]["epoch"]["head"]==epoch["head"]
                and r["recipe"]["epoch"]["tree"]==epoch["tree"] and r["recipe"]["epoch"]["effective_source_digest"]==epoch["effective_source_digest"],
                "provider source epoch differs")
        t=graph.statement(decl);o=graph.origin(decl)
        require(t and o and o[:2]==(module,"THEOREM") and t["type_sha256"]==r["type_sha256"]==r["recipe"]["type_sha256"] and set(t["axioms"])<=AXIOMS,
                "materialized provider atlas differs")
        members=graph.closure(decl)
        require(graph.check_closed(members) and digest(sorted(members-{decl}))==r["recipe"]["membership_sha256"],"provider expanded closure differs")
        parents={n for n in members-{decl} if re.fullmatch(r"R8Provider_[0-9a-f]{32}\.result",n)}
        require(parents==set(r["parents"]) and parents<=by.keys() and
                all(by[n]["generation"]<r["generation"] for n in parents),"cyclic or missing provider generation")
    graph._verified_provider_registry=epoch["provider_registry_sha256"]
