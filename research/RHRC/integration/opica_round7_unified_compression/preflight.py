"""Real compiler/isolated worker calibration; no RH or research claim."""
from __future__ import annotations
import argparse
from pathlib import Path
import shutil
from .common import AXIOMS,digest,require,safe_output,write,sha
from .research_controller import checked_run,worker_config,read_members,lean_json
from ..opica_composition.contracts import SearchBudget
from ..opica_composition.executor import worker_environment
from ..opica_composition.inventory import expression_hash

def run(stage,out,tmpfs):
    out=safe_output(out);work=tmpfs/"r7-calibration";work.mkdir()
    try:
        budget=SearchBudget(wall_seconds=180)
        worker=worker_config(stage,budget);before=worker_environment(worker)
        table=[]
        for n,m in (("And.intro","Init.Prelude"),
              ("isEmpty_iff_isVoid","Zeta23Arithmetic.Lib.General.LinearAlgebra.Base"),
              ("Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel.geometric_remainder",
               "Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel")):
            table.append({"id":digest({"declaration":n,"module":m}),"declaration":n,"module":m,"role":"constant"})
        c=lambda i:{"tag":"const","constant_id":table[i]["id"]}
        local=lambda i:{"tag":"local","binder_slot":i}
        app=lambda fn,*xs:{"tag":"app","function":fn,"arguments":list(xs)}
        plan=app(c(0),app(c(1),local(0)),app(c(2),local(1),local(2),local(3)))
        imports="import Calibration\nimport CandidateAudit\n"
        target="`OPICAUnifiedR7.Calibration.crossLibraryTarget \"value\""
        freeze=work/"freeze";freeze.mkdir()
        expected=checked_run(worker,freeze,"TargetFreeze.lean",imports+
                 "run_cmd OPICAUnifiedR7.Candidate.exportFrozenTarget "+target+"\n",budget,b"OPICA_TARGET")
        require(expected["status"]=="STOCK_KERNEL_PASS","calibration type export failed")
        result=[]
        for lane,denied in (("producer",[]),("independent",[]),("forbidden-donor",["isEmpty_iff_isVoid"])):
            dest=work/lane;dest.mkdir()
            body=imports+"run_cmd OPICAUnifiedR7.Candidate.runAttempt "+target+" "+lean_json(plan)+" "+lean_json(table)+" "+lean_json(denied)+" \"[]\" true\n"
            row=checked_run(worker,dest,"OpicaAttempt.lean",body,budget,b"R7_CANDIDATE")
            if denied:
                require(row["status"]!="STOCK_KERNEL_PASS" and
                        "R7 forbidden transitive dependency" in (dest/"OpicaAttempt.lean.log").read_text(errors="replace"),
                        "forbidden donor negative control did not reject for the intended reason")
            else:
                require(row["status"]=="STOCK_KERNEL_PASS" and
                        expression_hash(row["result"]["type_expression"])==expression_hash(expected["result"]),
                        "actual calibration proof/type failed")
                members=read_members(dest)
                require({"isEmpty_iff_isVoid",table[2]["declaration"]}<=members,"calibration did not use both libraries")
                result.append({"record":row["result"],"members":sorted(members)})
        require(result[0]==result[1],"independent calibration replay differs")
        # Rebuild a direct theorem body using the closed provider recipe.
        # Both positive replays must remove the provider and downstream names.
        provider="OPICAUnifiedR7.Calibration.providerOriginal"
        downstream="OPICAUnifiedR7.Calibration.downstreamOriginal"
        provider_plan={"tag":"local","binder_slot":1}
        recomposed=[]
        for label,path in (("provider-first",[downstream]),("provider-replay",[downstream]),("provider-bad",[provider])):
            dest=work/label;dest.mkdir()
            command="run_cmd OPICAUnifiedR7.Candidate.runRecompose `"+provider+" #["+", ".join("`"+n for n in path)+"] "
            actual=checked_run(worker,dest,"OpicaAttempt.lean",imports+command+
                lean_json(provider_plan)+" "+lean_json([])+" "+lean_json([provider,downstream])+" "+lean_json([])+" true\n",budget,b"R7_CANDIDATE")
            if label=="provider-bad":
                require(actual["status"]!="STOCK_KERNEL_PASS" and "R7 cyclic recomposition path" in
                    (dest/"OpicaAttempt.lean.log").read_text(errors="replace"),"cyclic provider control failed")
            else:
                require(actual["status"]=="STOCK_KERNEL_PASS","actual provider replacement failed")
                members=read_members(dest)
                require(not {provider,downstream}&members,"provider proof alias was retained")
                recomposed.append((actual["result"],sorted(members)))
        require(recomposed[0]==recomposed[1],"provider replacement replay differs")
        write(out/"provider-calibration.json",{"status":"PASS_CALIBRATION_ONLY","independent_replay":True,
              "no_provider_alias":True,"cycle_rejected":True,"closure_count":len(recomposed[0][1])})
        # Exercise the actual exporter and graph/atlas transport before launching
        # the much larger compiler partitions. Keep the manual proof calibration
        # separate from retrieval and graph controls.
        from .compiler_export import batch
        from .dependency_graph import Graph
        from .transport import export_graph,reconstruct
        from ..opica_composition.contracts import TargetSpec,GrammarProfile,PER_ATTEMPT_GATES
        from ..opica_composition.composition_search import retrieve
        from types import SimpleNamespace
        import time
        roots=[(t["declaration"],t["module"]) for t in table]
        b=batch(stage,out/"calibration-export",sorted({m for _,m in roots[1:]}),roots,
                deadline=time.monotonic()+900,calibration=True)
        require(b["status"]=="COMPLETE","actual calibration compiler export incomplete")
        graph=Graph(out/"calibration.sqlite")
        try:
            graph.add_edges(out/"calibration-export/edges.jsonl")
            graph.add_types(out/"calibration-export/types.jsonl")
            graph.add_failures(out/"calibration-export/type-failures.jsonl")
            for name,module in roots:
                require(graph.statement(name)["module"]==module and graph.check_closed(graph.closure(name)),
                        "actual calibration root graph differs")
            # Actually retrieve and execute a cross-library plan from compiler
            # DAGs; the known manual calibration above remains a separate control.
            statement="OPICAUnifiedR7.Calibration.crossLibraryTarget"
            spec=TargetSpec("calibration-retrieval",statement,"Calibration",expression_hash(expected["result"]),
                 {t["id"]:t["declaration"] for t in table},sorted(AXIOMS),["Calibration"],
                 list(PER_ATTEMPT_GATES),"value",[statement])
            statements=[{"declaration":name,"module":module,
                 "type_expression":graph.statement(name)["type_expression"],
                 "type_sha256":graph.statement(name)["type_sha256"]} for name,module in roots]
            retrieval_budget=SearchBudget(candidates=8,term_nodes=16384,wall_seconds=120)
            proposals,complete,receipt=retrieve(SimpleNamespace(statements=statements),
                spec,GrammarProfile([statement],[]),retrieval_budget,expected["result"])
            attempts=[];success=False
            for i,p in enumerate(proposals[:4]):
                dest=work/f"retrieved-{i:02d}";dest.mkdir()
                body=imports+"run_cmd OPICAUnifiedR7.Candidate.runAttempt "+target+" "+lean_json(p["term_plan"])+" "+lean_json(table)+" "+lean_json([statement])+" \"[]\" true\n"
                actual=checked_run(worker,dest,"OpicaAttempt.lean",body,budget,b"R7_CANDIDATE")
                attempts.append({"candidate":p["action_id"],"status":actual["status"]})
                if actual["status"]=="STOCK_KERNEL_PASS" and expression_hash(actual["result"]["type_expression"])==spec.expected_type_hash:
                    members=read_members(dest)
                    if {table[1]["declaration"],table[2]["declaration"]}<=members:
                        success=True;break
            write(out/"calibration-retrieval.json",{"candidate_count":len(proposals),"complete":complete,
                 "provenance":receipt,"attempts":attempts,"cross_library_kernel_pass":success,
                 "scope":"CALIBRATION_ONLY"})
            require(success,"automatic cross-library retrieval calibration did not pass")
            export_graph(graph,out,{"epoch":"CALIBRATION_ONLY"})
        finally:graph.db.close()
        reconstruction=reconstruct(out,out/"calibration-independent.sqlite")
        require(reconstruction["declarations"]>0 and reconstruction["atlas"]==3
                and not reconstruction["missing_dependency_nodes"],"independent calibration graph transport differs")
        require(worker_environment(worker)==before,"calibration import objects changed")
    finally:
        # Preserve actual worker diagnostics even if a calibration fails.
        shutil.copytree(work,out/"native-evidence",dirs_exist_ok=True)
        shutil.rmtree(work)
    write(out/"PREFLIGHT.json",{"schema":"OPICA_R7_NATIVE_PREFLIGHT_V1","status":"PASS",
          "compiler_type_sha256":expression_hash(expected["result"]),"closure_count":len(result[0]["members"]),
          "cross_library":True,"independent_replay":True,"forbidden_donor_refused":True,
          "actual_compiler_graph":True,"independent_graph_reconstruction":True,
          "automatic_cross_library_retrieval":True,"provider_recomposition":True,
          "authority":"CALIBRATION_ONLY","RH":"OPEN"})
    from .transport import seal
    seal(out)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for k in ("stage","out","tmpfs"):a.add_argument(k,type=Path)
    x=a.parse_args();run(x.stage,x.out,x.tmpfs)
