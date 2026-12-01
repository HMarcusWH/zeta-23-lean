"""Real isolated stock replay, alternate kernel and fresh named provider authority."""
from __future__ import annotations
import json
import re
import shutil
import subprocess
import time
from pathlib import Path
from .policy import REPO,OPEN,read,script,policy_digest,PROFILE,VERIFICATION
from .compiler import register,cleanup_objects
from .freeze import arithmetic_members
from .dispositions_v2 import scoped_rejection
from ..opica_round7_unified_compression.named_replay import check_named_replay
from ..opica_round7_unified_compression.common import HERE as BASE,AXIOMS,EDGES,canonical,digest,load,loads,require,sha,write,rows
from ..opica_round7_unified_compression.compiler_export import run,parse_log
from ..opica_round7_unified_compression.research_controller import lean_json,full_closure,source as base_source
from ..opica_round7_unified_compression.recursive_provider import stock
from ..opica_round7_unified_compression.qualification_audit import stock_receipt
from ..opica_round7_unified_compression.alternate import check_log
from ..opica_round7_unified_compression.transport import seal,verify,graph_fingerprint
from ..opica_composition.executor import lean_name,lean_string
from ..opica_composition.contracts import TargetSpec,SearchBudget
from ..opica_composition.inventory import expression_hash
from ..opica_composition.canonical import digest as plan_digest
from ..opica_composition.proposals import validate_plan

TOKENS={"P1":"s1-bad-weight-summable","P2":"s1-population-selection","P3":"s1-quantitative-confinement",
        "P4":"s1-conditional-closure","P5":"s1-independent-supplier","SUPPLIER":"msm-canary-supplier",
        "CONSUMER":"msm-canary-consumer"}
def source(f,candidate,providers,result_name="OpicaAttempt.result",write_members=True):
    require(f["policy_sha256"]==policy_digest() and f["epoch"]["profile"]==PROFILE,"source policy differs")
    spec=TargetSpec.from_dict(f["target"]);lean_name(result_name)
    require(result_name=="OpicaAttempt.result" or re.fullmatch(r"R8Provider_[a-f0-9]{32}\.result",result_name),"unreviewed result name")
    if candidate["kind"]=="restricted":
        p=candidate["plan"];validate_plan(p,SearchBudget.from_dict(f["budget"]))
        require(candidate["id"]==plan_digest(p,domain="OPICA_BOUNDED_COMPOSITION_PLAN_V1"),"candidate plan changed")
        return base_source(f,p,result_name=result_name,write_members=write_members)
    require(candidate["kind"]=="reviewed-support" and f.get("support_script"),"unreviewed candidate source")
    row,path=script(f["target_policy"]["id"])
    require(f["support_script"]["sha256"]==sha(path) and f["support_script"]["path"]==row["path"],
            "sealed support source differs")
    by={r["target"]:r for r in providers}
    required={n:by[n]["receipt_sha256"] for n in row["prerequisites"]}
    require(required==f["prerequisite_receipts"],"support prerequisite authority differs")
    require(candidate["id"]==digest({"script":sha(path),"parents":required}),"support candidate identity differs")
    body=path.read_text(encoding="utf-8").replace("@RESULT@",result_name)
    for token in row["tokens"]:
        r=by[TOKENS[token]]
        require(r["status"]=="QUALIFIED_MATERIALIZED" and r["declaration"] in spec.allowed_constants.values()
                and r["module"] in spec.imports,"support donor not frozen")
        body=body.replace("@"+token+"@",lean_name(r["declaration"]))
    require(not re.search(r"@[A-Z0-9_]+@",body),"unfilled support proof token")
    return ("".join("import "+lean_name(n)+"\n" for n in spec.imports)+"import MSMNamedAudit\n"
            +"set_option maxHeartbeats "+str(SearchBudget.from_dict(f["budget"]).heartbeats)+"\n"+body+
            "\nrun_cmd OPICAMSM.NamedAudit.checkNamedExisting "+chr(96)+result_name+" "+chr(96)+spec.declaration+" "+
            lean_string(spec.target_kind)+" "+lean_json(spec.forbidden_constants)+" "+lean_json(f["denial_prefixes"])+" "+
            ("true" if write_members else "false")+"\n")

def choices(plan,providers):
    f=plan["frozen"];choices=[]
    if f.get("support_script"):
        if set(f["support_script"]["prerequisites"])<= {r["target"] for r in providers}:
            choices.append({"kind":"reviewed-support","id":digest({"script":f["support_script"]["sha256"],"parents":f["prerequisite_receipts"]})})
    choices.extend({"kind":"restricted","id":r["action_id"],"plan":r["term_plan"]} for r in plan.get("candidates",[]))
    require(len({x["id"] for x in choices})==len(choices),"duplicate frozen candidate")
    return choices

def build_imports(stage,f,work,deadline):
    spec=TargetSpec.from_dict(f["target"])
    imports=[m for m in spec.imports if m.startswith(("Zeta23","R7Prop_","R8Provider_","R7MSM_"))]
    require(run(stage,["lake","build",*sorted(set(imports)),"MSMNamedAudit","CandidateAudit","ComparatorTarget","UnifiedExport"],
                work/"imports.log",max(1,min(10800,int(deadline-time.monotonic()))))==0,"MSM proof imports blocked")

def audit(graph,a,mem,f,reference=None,*,check_cap=True):
    comp=full_closure(graph,a,f,mem)
    members=mem-{"OpicaAttempt.result"};denied=set(TargetSpec.from_dict(f["target"]).forbidden_constants)
    require(not members&denied and not any(n.startswith(p) for n in members for p in f["denial_prefixes"]),
            "MSM forbidden dependency")
    arith=arithmetic_members(graph,members)
    if f.get("ablation") and check_cap:
        require(len(arith)<=f["ablation"]["cap"],"REJECTED_ARITHMETIC_OVER_CAP")
    if f["epoch"].get("projection_source_digest"):
        allowed=set(f.get("projected_native_modules",[]))
        require(allowed,"projected native membership policy absent")
        require(all(not (graph.origin(n)[0]=="Zeta23" or graph.origin(n)[0].startswith("Zeta23."))
                    or graph.origin(n)[0] in allowed for n in members),"projected proof uses excluded native mathematics")
    return {**comp,"arithmetic_count":len(arith),"arithmetic_sha256":digest(sorted(arith)),
            "native_count":sum(graph.origin(n)[0]=="Zeta23" or graph.origin(n)[0].startswith("Zeta23.") for n in members),
            "proof_dag_nodes":len(a["proof_expression"]["nodes"]),
            "outside_reference_count":len(arith-reference["members"]) if reference else None,
            "proof_dag_bytes":len(canonical(a["proof_expression"])),"type_sha256":expression_hash(a["type_expression"]),
            "proof_sha256":expression_hash(a["proof_expression"]),"axioms":a["axioms"],
            "modules":len({graph.origin(n)[0] for n in members})}

def alternate(stage,f,candidate,providers,work,deadline,graph=None):
    spec=TargetSpec.from_dict(f["target"])
    from ..opica_round7_unified_compression.checker_environment import configure
    configure(stage,work/"CHECKER_ENVIRONMENT.json")
    path=stage/"r7_candidate_comparator";path.mkdir(exist_ok=False)
    cfg=stage/"lakefile.toml";original=cfg.read_bytes()
    try:
        # Fresh request in the actual alternate environment, same independently fixed type.
        body=source(f,candidate,providers)
        fresh,mem=stock(stage,work/"fresh-stock",body,deadline)
        for n,data in {
            "OpicaAttempt":source(f,candidate,providers,write_members=False),
            "R7Challenge":"import "+spec.module+"\nimport ComparatorTarget\nrun_cmd OPICAUnifiedR7.Comparator.challenge "+chr(96)+spec.declaration+" "+lean_string(spec.target_kind)+"\n",
            "R7Solution":"import OpicaAttempt\nimport ComparatorTarget\nrun_cmd OPICAUnifiedR7.Comparator.solution "+chr(96)+spec.declaration+" "+lean_string(spec.target_kind)+"\n"
        }.items():
            file=path/(n+".lean");file.write_text(data,encoding="utf-8")
            with cfg.open("ab") as stream:stream.write(("\n[[lean_lib]]\nname = "+json.dumps(n)+"\nsrcDir = "+json.dumps(path.name)+"\n").encode())
        conf=path/"comparator.json"
        write(conf,{"challenge_module":"R7Challenge","solution_module":"R7Solution","theorem_names":["r7_candidate"],
                    "permitted_axioms":spec.allowed_axioms,"enable_nanoda":True})
        write(work/"overlay.json",{p.name:sha(p) for p in sorted(path.iterdir())})
        comparator_start=time.monotonic()
        comparator_exit=run(stage,["lake","comparator","--config",str(conf.relative_to(stage))],work/"comparator.log",
                    max(1,int(deadline-time.monotonic())))
        write(work/"COMPARATOR_RESOURCE.json",{"schema":"OPICA_MSM_COMPARATOR_RESOURCE_V1",
              "elapsed_ms":int((time.monotonic()-comparator_start)*1000),"exit_code":comparator_exit,
              "log_sha256":sha(work/"comparator.log"),"scope":"OBSERVED_COMPARATOR_WALL_TIME"})
        require(comparator_exit==0,"MSM alternate comparator incomplete")
        check_log(work/"comparator.log")
        if f["epoch"].get("projection_source_digest"):
            require(graph is not None,"projected compiler graph consumer absent")
            exp=work/"projection-export";exp.mkdir()
            driver=exp/"ProjectionProofExport.lean"
            driver.write_text("import UnifiedExport\nimport OpicaAttempt\nrun_cmd OPICAUnifiedR7.exportRootClosure #[(\"OpicaAttempt.result\", \"OpicaAttempt\")] false #[] 0\n",encoding="utf-8")
            require(run(stage,["lake","env","lean","-R",str(exp),str(driver)],exp/"compiler.log",600)==0,
                    "projected compiler proof export failed")
            r=parse_log(exp/"compiler.log",exp,[("OpicaAttempt.result","OpicaAttempt")],True)
            require(r["type_failures"]==0 and r["uninspectable_values"]==0,"projected actual proof closure incomplete")
            observed=set()
            for item in rows(exp/"edges.jsonl"):
                name=item["name"];observed.add(name)
                if name=="OpicaAttempt.result":continue
                old=graph.db.execute("SELECT raw FROM node WHERE name=?",(name,)).fetchone()
                require(old and old[0]==canonical(item),"projected proof dependency identity differs: "+name)
            require(observed==mem,"projected compiler members differ")
            write(exp/"PROJECTION_REPLAY.json",{"membership_sha256":digest(sorted(mem)),"status":"PASS_ACTUAL_PROJECTED_GRAPH_REPLAY","claims":OPEN})
        return fresh,mem
    finally:
        cfg.write_bytes(original);shutil.rmtree(path);cleanup_objects(stage,{"OpicaAttempt","R7Challenge","R7Solution"})

def qualify(stage,graph,plan,candidate,providers,work,deadline,reference=None):
    work.mkdir();f=plan["frozen"];require(digest(f)==plan["freeze_sha256"],"frozen target changed")
    result={"target":f["target_policy"]["id"],"candidate":candidate,"freeze_sha256":digest(f),
            "status":"BLOCKED_OR_REJECTED","claims":OPEN}
    start=time.monotonic()
    try:
        build_imports(stage,f,work,deadline)
        body=source(f,candidate,providers)
        try:
            first,m=stock(stage,work/"producer",body,deadline)
        except (ValueError,OSError,subprocess.SubprocessError):
            negative=scoped_rejection(work/"producer",body)
            if negative is None:raise
            try:stock(stage,work/"independent",body,deadline)
            except (ValueError,OSError,subprocess.SubprocessError):pass
            other=scoped_rejection(work/"independent",body)
            require(other and other["diagnostic_sha256"]==negative["diagnostic_sha256"],
                    "scoped negative did not independently replay")
            result.update({"status":"REJECTED_SCOPED_APPLICATION","negative_receipts":{"producer":negative,"independent":other},
                           "elapsed_ms":int((time.monotonic()-start)*1000)})
            write(work/"QUALIFICATION.json",result);seal(work);return result
        second,n=stock(stage,work/"independent",body,deadline)
        require(first==second and m==n,"independent stock proof differs")
        comp=audit(graph,first,m,f,reference,check_cap=False)
        result["stock_status"]="PASS_EXACT_STOCK";result["closure"]=comp
        if f.get("ablation") and comp["arithmetic_count"]>f["ablation"]["cap"]:
            for folder in ("producer","independent"):
                a,b=stock_receipt(work/folder,body)
                require(a==first and b==m,"arithmetic rejection stock receipt differs")
            result.update({"status":"REJECTED_ARITHMETIC_OVER_CAP",
                           "compiler_result_sha256":digest(first),
                           "membership_sha256":comp["candidate_membership_sha256"],
                           "arithmetic_cap":f["ablation"]["cap"],
                           "proof_receipts":{k:sha(work/k/"STOCK_REPLAY.json") for k in ("producer","independent")},
                           "elapsed_ms":int((time.monotonic()-start)*1000)})
            write(work/"QUALIFICATION.json",result);seal(work);return result
        fresh,n=alternate(stage,f,candidate,providers,work,deadline,graph)
        require(first==fresh and m==n and audit(graph,fresh,n,f,reference)==comp,"alternate fresh proof/closure differs")
        # Independent actual evidence consumer, not merely a checker return code.
        for folder in ("producer","independent","fresh-stock"):
            a,b=stock_receipt(work/folder,body)
            require(a==first and b==m,"raw proof replay receipt differs")
        check_log(work/"comparator.log")
        result.update({"status":"QUALIFIED_EXACT_PROPOSITION","alternate_kernel":"PASS","closure":comp,
                       "compiler_result_sha256":digest(first),"type_sha256":comp["type_sha256"],
                       "proof_sha256":comp["proof_sha256"],"membership_sha256":comp["candidate_membership_sha256"],
                       "proof_scope":"CALIBRATION_ONLY" if f["target_policy"].get("calibration") else
                       "TERMINAL_CANDIDATE_ONLY" if f["target_policy"].get("terminal_candidate") else "EXACT_TARGET_ONLY",
                       "proof_receipts":{k:sha(work/k/"STOCK_REPLAY.json") for k in ("producer","independent","fresh-stock")},
                       "alternate_log_sha256":sha(work/"comparator.log")})
    except (ValueError,OSError,KeyError,TypeError,RuntimeError,subprocess.SubprocessError) as exc:result["reason"]=str(exc)[:1500]
    result["elapsed_ms"]=int((time.monotonic()-start)*1000)
    write(work/"QUALIFICATION.json",result);seal(work)
    return result

def materialize(stage,overlay,graph,plan,candidate,qualified,providers,work,deadline,generation,*,narrow=False):
    """No archived compiler objects become proof inputs. Rebuild the qualified recipe twice."""
    f=plan["frozen"];require(qualified["status"]=="QUALIFIED_EXACT_PROPOSITION" and
            qualified["alternate_kernel"]=="PASS" and qualified["freeze_sha256"]==digest(f)
            and qualified["candidate"]==candidate,"unqualified named provider")
    t=f["target_policy"]
    require(not t.get("calibration") or f["epoch"]["msm_scope"]=="canary","calibration proof cannot be provider")
    require(not t.get("terminal_candidate") or narrow and t["id"]=="s1-conditional-closure","terminal provider excluded")
    work.mkdir();pid=digest({"epoch":f["epoch"],"target":t["id"],"candidate":candidate,"proof":qualified["proof_sha256"]})
    module="R8Provider_"+pid[:32];decl=module+".result"
    require(graph.origin(decl) is None,"provider already present")
    body=source(f,candidate,providers,result_name=decl)
    a,m=stock(stage,work/"producer",body,deadline,module)
    b,n=stock(stage,work/"independent",body,deadline,module)
    require(a==b and m==n and digest(sorted(m-{decl}))==qualified["membership_sha256"],"fresh named proof membership differs")
    transport=check_named_replay(a,decl,qualified["compiler_result_sha256"],qualified["proof_sha256"],qualified["type_sha256"])
    write(work/"NAMED_REPLAY_TRANSPORT.json",transport)
    request=work/(module+".lean")
    request.write_text(source(f,candidate,providers,result_name=decl,write_members=False),encoding="utf-8")
    register(stage,overlay,module,request)
    require(run(stage,["lake","build",module],work/"named-build.log",max(1,min(900,int(deadline-time.monotonic()))))==0,
            "named provider actual build failed")
    export=work/"export";export.mkdir()
    d=export/"ProviderExport.lean"
    d.write_text("import UnifiedExport\nimport "+module+"\nrun_cmd OPICAUnifiedR7.exportRootClosure #[("+
                 json.dumps(decl)+", "+json.dumps(module)+")] false #[] 0\n",encoding="utf-8")
    require(run(stage,["lake","env","lean","-R",str(export),str(d)],export/"compiler.log",600)==0,"named provider export failed")
    parsed=parse_log(export/"compiler.log",export,[(decl,module)],True)
    require(parsed["type_failures"]==0 and parsed["uninspectable_values"]==0,"named provider export incomplete")
    # Any failure here aborts the disposable stage and working graph; no continuation on corrupted state.
    graph.add_edges(export/"edges.jsonl");graph.add_types(export/"types.jsonl");graph.add_failures(export/"type-failures.jsonl")
    require(graph.closure(decl)==m and graph.statement(decl)["type_sha256"]==qualified["type_sha256"],
            "named provider actual closure differs")
    parents=sorted(x for x in m-{decl} if x.startswith("R8Provider_"))
    prior={r["declaration"]:r for r in providers}
    require(set(parents)<=prior.keys() and all(prior[x]["generation"]<generation for x in parents),"provider parent cycle or missing parent")
    result={"id":pid,"target":t["id"],"module":module,"declaration":decl,"generation":generation,"parents":parents,
            "calibration":t.get("calibration",False),"terminal_candidate":t.get("terminal_candidate",False),
            "type_sha256":qualified["type_sha256"],"proof_sha256":qualified["proof_sha256"],
            "membership_sha256":qualified["membership_sha256"],"receipt_sha256":digest(qualified),
            "source_sha256":sha(request),"epoch":f["epoch"],"frozen":f,"candidate":candidate,
            "named_replay_transport":transport,
            "status":"QUALIFIED_MATERIALIZED","claims":OPEN}
    write(work/"PROVIDER.json",result);seal(work)
    return result
