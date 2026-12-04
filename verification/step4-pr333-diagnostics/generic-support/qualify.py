"""Check a frozen group of generic support theorems on the authenticated source."""
import argparse
import copy
import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(Path.cwd() / "verification/step4-pr333"))
import closure_successor as closure
import replay_successor as replay
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require

MANIFEST = json.loads((HERE / "manifest.json").read_bytes())
SOURCE, TREE = MANIFEST["source"], MANIFEST["tree"]
MODULES, ALL = MANIFEST["modules"], MANIFEST["roots"]
GROUPS = {"budgets": 10, "finite": 4, "geometry": 7}
QMODULE = "Zeta23Arithmetic.Research.Step4Compression.S4Q.QuotientCovolume"
Q01 = "Zeta23Arithmetic.Research.Step4Compression.S4Q.gram_block_schur_quotient_det"
QNS = "Zeta23Arithmetic.Research.Step4Compression.S4Q."
FORBIDDEN = {"RiemannHypothesis", "sorryAx", QNS + "covolumeSq_append_le_of_quotient",
             QNS + "heightLe_volume_rows_of_quotient_receipt"}
PINS = ["5518bf83860bab48e8d53f1f447cdd6c50c30c3f", "f6dc8afe8c916c03f89fe94a4ae7150da28f9e37",
        "76e1c118b0700b4ceafe99532e887d6431625e1a"]

def write(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def read(path):
    return json.loads(path.read_bytes())

def run(stage, out, name, args):
    with (out / (name + ".log")).open("wb") as stream:
        status = subprocess.run(args, cwd=stage, stdout=stream, stderr=subprocess.STDOUT).returncode
    if status:
        print(name, (out / (name + ".log")).read_text(errors="replace")[-5000:], flush=True)
    return status == 0

def group_rows():
    group = os.environ["GENERIC_GROUP"]
    rows = [row for row in ALL if row["group"] == group]
    require(len(rows) == GROUPS[group], "wrong group denominator")
    return rows

def selected(rows, registered, registry, candidates):
    mandatory = set(registry["support_acceptance"]["mandatory_all_units"])
    units = {r["unit"] for r in rows}
    wanted = sorted((r["unit"], r["root"], r["expected"], MODULES[r["module"]]["file"],
                     r["fixture"].split(".")[-1]) for r in rows)
    actual = sorted((r["unit_id"], r["root"], r["expected"], r["file"], replay.expected_name(r))
                    for r in registered if r.get("unit_id") in units)
    require(wanted == actual and units <= mandatory, "changed frozen root, fixture or unit")
    for row in rows:
        fixture = MODULES[row["fixture"]]
        fixture_name = row["fixture"].split(".")[-1]
        require(candidates["expected_type_sources"][fixture_name] == fixture["freeze"] and
                replay.revision(fixture["freeze"] + ":" + fixture["frozen_file"]) == fixture["blob"] and
                replay.revision(SOURCE + ":" + fixture["frozen_file"]) == fixture["blob"], "wrong fixture freeze")

def registry_inputs():
    candidates, extensions, intake, registry = [replay.frozen_json(replay.M39_HEAD, n) for n in
        ("CANDIDATES.json", "RESEARCH_EXTENSION_CONTRACTS.json", "M15_M22_INTAKE.json", "CONTRACTS.json")]
    original, _, _ = replay.select_scope(candidates, extensions, intake, registry, "generic", "original")
    return original, registry, candidates

def modules_for(modules):
    ordered = []
    def visit(mod):
        if mod in ordered:
            return
        for dep in MODULES[mod]["imports"]:
            if dep.split(".")[0] != "Mathlib":
                visit(dep)
        ordered.append(mod)
    for mod in modules:
        visit(mod)
    return ordered

def build_modules(rows):
    return modules_for([r[key] for r in rows for key in ("module", "fixture")])

def binding(stage, out, rows):
    require((replay.revision("HEAD"), replay.revision("HEAD^{tree}")) == (SOURCE, TREE), "wrong source checkout")
    ctx = read(out / "successor-inputs.json")
    require(tuple(ctx[k] for k in ("head","tree","epoch","scope","purpose")) ==
            (SOURCE, TREE, "generic", "original", "independent-repeat"), "wrong original stage")
    inventory = read(out / "stage-inventory.json")
    require(replay.tracked_inventory(stage) == inventory, "stage inventory changed")
    staged_intake = replay.frozen_json(replay.M39_HEAD, "M24_M26_INTAKE.json")
    for mod in build_modules(rows):
        record = MODULES[mod]
        require(replay.permitted_source(record["file"], "generic", "original", staged_intake), "scope-excluded module: " + mod)
        path = stage / record["file"]
        require(subprocess.check_output(["git","hash-object",str(path)], text=True).strip() == record["blob"] and
                re.findall(r"(?m)^(?:public )?import\s+(\S+)\s*$", path.read_text()) == record["imports"],
                "changed staged module or imports: " + mod)
        if "freeze" in record:
            require(ctx["expected_type_sources"][mod.split(".")[-1]] == record["freeze"], "changed staged fixture")
        else:
            require(replay.revision(SOURCE + ":" + record["file"]) == record["blob"], "changed authored module")
    return {"source": SOURCE, "tree": TREE, "wrapper": os.environ["GITHUB_SHA"], "job": os.environ["GITHUB_JOB"],
            "run": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "group": os.environ["GENERIC_GROUP"],
            "source_identity_sha256": closure.sha256(out / "source-identity.json"),
            "stage_inventory_sha256": closure.sha256(out / "stage-inventory.json"),
            "successor_inputs_sha256": closure.sha256(out / "successor-inputs.json"),
            "manifest_sha256": closure.sha256(HERE / "manifest.json"), "driver_sha256": closure.sha256(HERE / "qualify.py"),
            "alternate_driver_sha256": closure.sha256(HERE / "alternate.lean")}

def object_path(stage, mod):
    return stage / ".lake/build/lib/lean" / Path(MODULES[mod]["file"]).with_suffix(".olean")

def object_digests(stage, rows):
    return {mod: closure.sha256(object_path(stage, mod)) for mod in build_modules(rows)}

def allow_node(name, origin, allowed):
    if name in FORBIDDEN or name.endswith(".RiemannHypothesis"):
        raise ValueError("forbidden dependency " + name)
    require(origin in allowed or origin.split(".",1)[0] in closure.STANDARD, "unapproved closure origin " + origin)
    if origin == QMODULE:
        require(name == Q01 or name.startswith(Q01 + "."), "unapproved cross-family quotient dependency " + name)

def parse_graph(path, roots):
    nodes = {}
    with path.open() as stream:
        for line in stream:
            record = json.loads(line)
            if "schema" in record:
                require(record == {"schema":"STEP4_DEPENDENCY_CLOSURE_V1","count":len(nodes),"roots":roots}
                        and not stream.read(1), "wrong closure terminator")
                return nodes
            name = record["name"]
            require(isinstance(name,str) and name and name not in nodes, "missing or duplicate declaration")
            kind = record["kind"]
            require(kind in closure.KINDS and (kind != "AXIOM" or name in closure.AXIOMS), "unapproved axiom or kind")
            for channel in closure.CHANNELS:
                refs = record[channel]
                require(isinstance(refs,list) and all(isinstance(n,str) and n for n in refs)
                        and refs == sorted(set(refs)), "invalid edge channel " + channel)
            regular = set(record["type_refs"]) | set(record["value_refs"]) | set(record["structural_refs"])
            require(set(record["instance_refs"]) <= regular, "unbound instance references")
            nodes[name] = (record["module"], kind, regular, [len(record[c]) for c in closure.CHANNELS])
    raise ValueError("missing closure terminator")

def reachable(nodes, root, mod, allowed):
    require(root in nodes and nodes[root][:2] == (mod, "THEOREM"), "wrong theorem origin")
    found = set()
    pending = [root]
    while pending:
        name = pending.pop()
        if name in found:
            continue
        require(name in nodes, "open dependency edge " + name)
        origin, _, edges, _ = nodes[name]
        allow_node(name, origin, allowed)
        found.add(name)
        pending.extend(edges - found)
    return found

def controls(out):
    inputs = registry_inputs()
    selected(ALL, *inputs)
    original, registry, _ = inputs
    mandatory = set(registry["support_acceptance"]["mandatory_all_units"])
    others = {r["unit_id"] for r in original if r.get("unit_id") in mandatory} - {r["unit"] for r in ALL}
    require(others == {"S34S.01","S4.Q01","S4.Q02","S4.Q03"} and len({r["root"] for r in ALL}) == 21
            and len({r["key"] for r in ALL}) == 21 and len({r["unit"] for r in ALL}) == 20, "wrong total population")
    def reject(fn, reason):
        try:
            fn()
        except ValueError as exc:
            require(reason in str(exc), "wrong challenge failure: " + str(exc))
        else:
            raise ValueError("negative control accepted: " + reason)
    bad = copy.deepcopy(ALL)
    bad[0]["expected"] = bad[1]["expected"]
    reject(lambda: selected(bad,*inputs), "changed frozen root")
    reject(lambda: selected([r for r in ALL if not r["expected"].endswith("S506bRate")],*inputs), "changed frozen root")
    nodes = {"r":("Proj","THEOREM",{"b"},[]),"b":("Mathlib.Test","DEFINITION",set(),[])}
    require(reachable(nodes,"r","Proj",{"Proj"}) == {"r","b"}, "positive reachability control")
    reject(lambda: reachable(nodes,"r","Wrong",{"Proj"}),"wrong theorem origin")
    reject(lambda: reachable({"r":nodes["r"]},"r","Proj",{"Proj"}),"open dependency edge")
    reject(lambda: allow_node("x","Zeta23.Unknown",{"Proj"}),"unapproved closure origin")
    reject(lambda: allow_node("RiemannHypothesis","Mathlib.Test",{}),"forbidden dependency")
    reject(lambda: allow_node(QNS+"quotient_gram_det_le_trace_power",QMODULE,{QMODULE}),"unapproved cross-family")
    case = out / "checker-control-fixture.jsonl"
    row = dict(name="r",module="Proj",kind="THEOREM",**{c:[] for c in closure.CHANNELS})
    end = {"schema":"STEP4_DEPENDENCY_CLOSURE_V1","count":1,"roots":[["r","Proj"]]}
    def parse_case(record):
        case.write_text(json.dumps(record)+"\n"+json.dumps(end)+"\n")
        return parse_graph(case,end["roots"])
    require(len(parse_case(row)) == 1, "positive graph parser control")
    reject(lambda: parse_case(dict(row,kind="AXIOM")), "unapproved axiom")
    reject(lambda: parse_case(dict(row,instance_refs=["absent"])), "unbound instance")
    case.unlink()
    write(out / "generic-controls.json", {"all_roots":21,"all_units":20,"group_roots":len(group_rows()),
          "positive":["rigid selector","graph parser","closed graph"],"negative":["swapped fixture","missing rate root",
          "wrong root origin","open edge","foreign origin","forbidden conclusion","foreign quotient","axiom","instance edge"]})

def stock(stage, out, rows):
    selected(rows,*registry_inputs())
    result = binding(stage,out,rows)
    profile = replay.direct_elaboration_profile("generic",(stage/"lakefile.toml").read_bytes())
    require(run(stage,out,"lean-version",["lake","env","lean","--version"]), "Lean unavailable")
    for mod in build_modules(rows):
        source = MODULES[mod]["file"]
        obj = object_path(stage,mod)
        obj.parent.mkdir(exist_ok=True,parents=True)
        require(run(stage,out,"module-"+mod,["lake","env","lean",*replay.direct_elaboration_args(source,profile),
                                                  "-o",str(obj),source]), "module failed: " + mod)
    proofs = []
    for row in rows:
        key,root,expected = row["key"],row["root"],row["expected"]
        prefix = f"import Lean\nimport {row['fixture']}\nimport {row['module']}\n"
        path = out / (key+"-stock.lean")
        path.write_text(prefix+f"example : {expected} := @{root}\n"+challenge(root,expected)+
                        f"\nset_option pp.universes false\n#print axioms {root}\n")
        require(run(stage,out,key+"-stock",["lake","env","lean",str(path)]), "stock failure: "+key)
        log = out/(key+"-stock.log")
        text = log.read_text()
        axioms = parse_axiom_report(root,text)
        require(text.count(MARKER)==1 and axioms is not None, "unverified type or axioms: "+key)
        proofs.append({**row,"stock_axioms":axioms,"stock_log":closure.sha256(log),"stock_challenge":closure.sha256(path)})
    left,right = rows[:2]
    path = out/"wrong-expected.lean"
    mods = sorted({left["module"],right["fixture"]})
    path.write_text("import Lean\n"+"".join(f"import {m}\n" for m in mods)+challenge(left["root"],right["expected"]))
    require(not run(stage,out,"wrong-expected",["lake","env","lean",str(path)]), "wrong expected type accepted")
    failed = (out/"wrong-expected.log").read_text().lower()
    require("m27" in failed and ("mismatch" in failed or "universe arit" in failed), "unexpected type control failure")
    write(out/"generic-stock.json",{**result,"object_sha256":object_digests(stage,rows),"roots":proofs})

def bound(stage,out,rows,receipt):
    for key,v in binding(stage,out,rows).items():
        require(receipt[key]==v,"changed binding: "+key)
    require(object_digests(stage,rows)==receipt["object_sha256"],"compiled object changed")

def check_closure(stage,out,rows):
    result=read(out/"generic-stock.json")
    bound(stage,out,rows,result)
    pairs=sorted([[r["root"],r["module"]] for r in rows])
    objects=out/"closure-objects"
    objects.mkdir()
    source=closure.HERE/"Step4Closure.lean"
    patched=objects/source.name
    old='if origin.toString.startsWith "Zeta23." then'
    new='if origin.toString.startsWith "Zeta23." || origin.toString.startsWith "Zeta23Arithmetic." then'
    body=source.read_text()
    require(body.count(old)==1, "upstream RH guard changed")
    patched.write_text(body.replace(old,new))
    require(run(stage,out,"closure-build",["lake","env","lean","--root="+str(objects),"-o",
                                           str(objects/"Step4Closure.olean"),str(patched)]), "extractor build")
    graph=out/"dependency-closure.jsonl"
    driver=out/"ClosureAudit.lean"
    driver.write_text("import Step4Closure\n"+"".join(f"import {m}\n" for m in sorted({m for _,m in pairs}))+
                      "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"+
                      "  Step4Closure.exportClosure #[\n"+",\n".join(f"    (`{n}, `{m})" for n,m in pairs)+
                      "\n  ] "+json.dumps(str(graph))+" true\n")
    require(run(stage,out,"closure-export",["lake","env","bash","-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$2" "$3"',"_",str(objects),
                "--root="+str(out),str(driver)]), "closure export failed")
    nodes=parse_graph(graph,pairs)
    union=set()
    for row in result["roots"]:
        key,root,mod=row["key"],row["root"],row["module"]
        allowed=set(modules_for([mod]))
        scope=reachable(nodes,root,mod,allowed)
        union.update(scope)
        destination=out/(key+"-closure.jsonl")
        with graph.open() as src,destination.open("w") as dst:
            for line in src:
                if json.loads(line).get("name") in scope:
                    dst.write(line)
            dst.write(json.dumps({"schema":"STEP4_DEPENDENCY_CLOSURE_V1","count":len(scope),"roots":[[root,mod]]})+"\n")
        own=parse_graph(destination,[[root,mod]])
        require(reachable(own,root,mod,allowed)==set(own)==scope,"per-root denominator differs")
        row["closure"]={"sha256":closure.sha256(destination),"declarations":len(scope),
          "edges":{c:sum(nodes[n][3][i] for n in scope) for i,c in enumerate(closure.CHANNELS)},
          "allowed_project_modules":sorted(allowed),
          "project_declarations":{n:nodes[n][0] for n in sorted(scope) if nodes[n][0] in allowed}}
    require(union==set(nodes),"unrequested declarations in union")
    result.update(stock_sha256=closure.sha256(out/"generic-stock.json"),union_sha256=closure.sha256(graph),
                  union_declarations=len(union),extractor_upstream=closure.sha256(source),extractor_sha256=closure.sha256(patched),
                  closure_driver_sha256=closure.sha256(driver))
    write(out/"generic-closures.json",result)

def alternate(stage,out,rows):
    result=read(out/"generic-closures.json")
    bound(stage,out,rows,result)
    require((out/"lean4lean-pins.txt").read_text().splitlines()==PINS and
            closure.sha256(out/"generic-stock.json")==result["stock_sha256"] and
            closure.sha256(out/"dependency-closure.jsonl")==result["union_sha256"],"changed qualification inputs")
    checker=Path(os.environ["RUNNER_TEMP"])/"step4-generic-support-lean4lean"
    for row in result["roots"]:
        key,mod,root=row["key"],row["module"],row["root"]
        require(row["closure"]["sha256"]==closure.sha256(out/(key+"-closure.jsonl")) and
                row["stock_log"]==closure.sha256(out/(key+"-stock.log")) and
                row["stock_challenge"]==closure.sha256(out/(key+"-stock.lean")),"changed root inputs")
        require(run(stage,out,key+"-alternate",["lake","env","bash","-c",
              'export LEAN_PATH="$1:$LEAN_PATH"; exec lean --run "$2" "$3" "$4"',"_",
              str(checker/".lake/build/lib/lean"),str(HERE/"alternate.lean"),mod,root]),"alternate failed: "+key)
        log=out/(key+"-alternate.log")
        markers=[s for s in log.read_text().splitlines() if s.startswith("GENERIC_FRESH ")]
        require(len(markers)==1 and re.fullmatch("GENERIC_FRESH "+re.escape(mod+" "+root)+r" [1-9][0-9]*",markers[0]),
                "missing exact alternate kernel receipt: "+key)
        row["lean4lean_declarations"]=int(markers[0].split()[-1])
        row["lean4lean_log_sha256"]=closure.sha256(log)
        write(out/(key+"-qualified.json"),{**{k:v for k,v in result.items() if k!="roots"},"root":row,
              "lean4lean_pins":PINS,"release_accepted":False})
    result.update(lean4lean_pins=PINS,qualification="EXACT_SCOPED_ROOTS",release_accepted=False)
    write(out/"generic-qualified.json",result)
    print("GENERIC_QUALIFIED",*(r["key"] for r in rows),flush=True)

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode",choices=("controls","bindings","stock","closure","alternate"))
    cli.add_argument("stage",type=Path);cli.add_argument("receipt",type=Path)
    args=cli.parse_args();stage=args.stage.resolve();out=args.receipt.resolve();out.mkdir(exist_ok=True,parents=True)
    if args.mode=="controls":
        controls(out)
    elif args.mode=="bindings":
        print(json.dumps(binding(stage,out,group_rows()),sort_keys=True))
    else:
        {"stock":stock,"closure":check_closure,"alternate":alternate}[args.mode](stage,out,group_rows())
