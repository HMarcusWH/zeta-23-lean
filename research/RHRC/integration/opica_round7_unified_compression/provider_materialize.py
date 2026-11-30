"""Fresh isolated named proof reconstruction and exact compiler atlas export."""
from __future__ import annotations
from pathlib import Path
import shutil
import time
import json
from .common import REPO,require,sha,digest,write
from .provider_registry import provider_identity
from .recursive_provider import stock
from .research_controller import source
from .compiler_export import run,parse_log
from ..opica_composition.inventory import expression_hash

def materialize(stage,overlay,graph,recipe,out,generation,deadline):
    out.mkdir();pid=provider_identity(recipe);module="R8Provider_"+pid[:32];decl=module+".result"
    require(graph.origin(decl) is None and not (overlay/(module+".lean")).exists(),"provider already exists")
    body=source(recipe["frozen"],recipe["plan"],result_name=decl)
    a,mem=stock(stage,out/"producer",body,deadline,module)
    b,mem2=stock(stage,out/"independent",body,deadline,module)
    require(a==b and mem==mem2 and a["name"]==decl,"named provider independent replay differs")
    original={**a,"name":"OpicaAttempt.result"}
    require(digest(original)==recipe["compiler_result_sha256"] and expression_hash(a["proof_expression"])==recipe["proof_expression_sha256"]
            and expression_hash(a["type_expression"])==recipe["type_sha256"] and digest(sorted(mem-{decl}))==recipe["membership_sha256"],
            "materialized provider differs from qualified proof")
    # Only freshly compiled objects from this worker are installed. Lake may
    # rebuild from the exact retained source; no old archive object is trusted.
    file=overlay/(module+".lean")
    config=stage/"lakefile.toml";before=config.read_bytes()
    objects=stage/".lake/build/lib/lean";native=out/"independent/native"
    installed=[]
    try:
        file.write_text(source(recipe["frozen"],recipe["plan"],result_name=decl,write_members=False),encoding="utf-8")
        with config.open("ab") as f:f.write(('\n[[lean_lib]]\nname = "'+module+'"\nsrcDir = "r8_provider_overlay"\n').encode())
        for obj in sorted(native.glob(module+".olean*")):
            dest=objects/obj.name;require(not dest.exists(),"provider object already present")
            installed.append(dest);shutil.copyfile(obj,dest)
        require(installed,"provider compiler object absent")
        # Compiler export of the freshly imported declaration, not inferred rows.
        exp=out/"export";exp.mkdir()
        driver=exp/"ProviderExport.lean";driver.write_text("import UnifiedExport\nimport "+module+
            "\nrun_cmd OPICAUnifiedR7.exportRootClosure #[("+json.dumps(decl)+", "+json.dumps(module)+")] false #[] 0\n",encoding="utf-8")
        require(run(stage,["lake","env","lean","-R",str(exp),str(driver)],exp/"compiler.log",max(1,min(600,int(deadline-time.monotonic()))))==0,"provider atlas export blocked")
        parsed=parse_log(exp/"compiler.log",exp,[(decl,module)],True)
        require(parsed["type_failures"]==0 and parsed["uninspectable_values"]==0,"provider atlas incomplete")
        # All insertion operations occur on a disposable generation graph.
        graph.add_edges(exp/"edges.jsonl");graph.add_types(exp/"types.jsonl");graph.add_failures(exp/"type-failures.jsonl")
        statement=graph.statement(decl);members=graph.closure(decl)
        require(statement["type_sha256"]==recipe["type_sha256"] and members==mem and graph.check_closed(members),"provider graph/stock closure differs")
        parents=sorted(n for n in members-{decl} if n.startswith("R8Provider_"))
        record={"id":pid,"module":module,"declaration":decl,"generation":generation,"recipe":recipe,
          "origin_target":recipe["origin_target"],"type_sha256":recipe["type_sha256"],"parents":parents,
          "status":"QUALIFIED_MATERIALIZED","source_sha256":sha(file),"fresh_stock_receipt_sha256":digest(a),
          "expanded_closure_count":len(members)-len(parents)-1,"proof_acceptance":"EXACT_PROVIDER_ONLY","RH":"OPEN"}
        write(out/"PROVIDER.json",record)
        return record
    except BaseException:
        config.write_bytes(before);file.unlink(missing_ok=True)
        for dest in installed:dest.unlink(missing_ok=True)
        # Compilation can create additional objects; no failed provider module may remain.
        for dest in (stage/".lake/build").rglob("*"):
            if dest.is_file() and dest.name.split(".")[0]==module:
                dest.unlink()
        raise
