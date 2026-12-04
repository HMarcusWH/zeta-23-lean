"""Qualify three frozen matrix roots on the sealed f105 Step 4 source."""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

SOURCE = "f105599ecd915326a9c17f2c4857e029aef58392"
TREE = "bf3d1a83e9da64c9de62d86eaecaf39baaf087d9"
PREFIX = "Zeta23Arithmetic.Research.Step4Compression.S4Q."
MODULE = PREFIX + "QuotientCovolume"
CANDIDATE = MODULE.replace(".", "/") + ".lean"
FIXTURE = "Step4PR333Expected/MatrixExpected.lean"
FROZEN = "62eba989e2d3c3ef3a691ed594ddd0792fb7a3ed"
CANDIDATE_BLOB = "0a4fe66a43d170c15262d15bad94354371aad825"
FIXTURE_BLOB = "38b86b224a598a01de0c0373ec32d646abe1e94a"
ROOTS = {
    "S4.Q01": PREFIX + "gram_block_schur_quotient_det",
    "S4.Q02": PREFIX + "psd_gram_singular_prefix_det_zero",
    "S4.Q03": PREFIX + "quotient_gram_det_le_trace_power",
}
FORBIDDEN = {"RiemannHypothesis", "sorryAx", PREFIX + "covolumeSq_append_le_of_quotient",
             PREFIX + "heightLe_volume_rows_of_quotient_receipt"}
REPO = Path.cwd()
sys.path.insert(0, str(REPO / "verification/step4-pr333"))
import closure_successor as closure
import replay_successor as replay
from intake_successor import MARKER, challenge
from m36_policy import parse_axiom_report, require


def expected(unit):
    return "Step4PR333Expected.Matrix." + unit.split(".")[1]


def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def load(path):
    return json.loads(path.read_bytes())


def oid(path):
    return subprocess.check_output(["git", "hash-object", str(path)], text=True).strip()


def digest(path):
    return closure.sha256(path)


def log_run(stage, out, command, name):
    path = out / (name + ".log")
    with path.open("wb") as stream:
        result = subprocess.run(command, cwd=stage, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        print(name, path.read_text(errors="replace")[-6500:], flush=True)
    return result.returncode == 0


def selected():
    data = [replay.frozen_json(replay.M39_HEAD, name) for name in (
        "CANDIDATES.json", "RESEARCH_EXTENSION_CONTRACTS.json", "M15_M22_INTAKE.json", "CONTRACTS.json")]
    candidates, extensions, intake, registry = data
    original, _, _ = replay.select_scope(candidates, extensions, intake, registry, "generic", "original")
    rows = [r for r in original if r.get("unit_id") in ROOTS]
    verify_rows(rows, registry)
    require(candidates["expected_type_sources"]["MatrixExpected"] == FROZEN, "wrong original fixture freeze")
    require(replay.revision(FROZEN + ":verification/step4-pr333/expected/MatrixExpected.lean") == FIXTURE_BLOB,
            "wrong frozen fixture blob")
    return rows


def verify_rows(rows, registry):
    actual = [(x["unit_id"], x["root"], x["expected"], x["file"]) for x in rows]
    wanted = [(u, n, expected(u), CANDIDATE) for u, n in ROOTS.items()]
    require(sorted(actual) == sorted(wanted), "changed frozen root, file, or expected type")
    mandatory = registry["support_acceptance"]["mandatory_all_units"]
    require(all(u in mandatory for u in ROOTS), "nonmandatory root")
    required = {u["unit_id"]: u for u in registry["units"]}
    require(all(required[u]["planned_root"] == name and not required[u]["requires_proofs"]
                for u, name in ROOTS.items()), "wrong registry root or proof prerequisites")


def checked_graph(path, roots):
    result = closure.outputs(path, roots)
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            require(row.get("name") not in FORBIDDEN, "forbidden dependency in compiled proof")
    return result


def controls(out):
    rows = selected()
    registry = replay.frozen_json(replay.M39_HEAD, "CONTRACTS.json")
    def reject(fn, reason):
        try:
            fn()
        except ValueError as error:
            require(reason in str(error), f"unexpected control error: {error}")
            return
        raise ValueError("negative control accepted: " + reason)
    reject(lambda: verify_rows(rows[:-1], registry), "changed frozen root")
    swapped = copy.deepcopy(rows)
    swapped[0]["expected"] = expected("S4.Q02") if swapped[0]["unit_id"] != "S4.Q02" else expected("S4.Q01")
    reject(lambda: verify_rows(swapped, registry), "changed frozen root")
    with tempfile.TemporaryDirectory() as tmp:
        graph = Path(tmp) / "test.jsonl"
        n = ROOTS["S4.Q01"]
        roots = [(n, MODULE)]
        def node(name, origin, kind):
            return dict(name=name,module=origin,kind=kind,**{key: [] for key in closure.CHANNELS})
        def case(origin="Mathlib.Test", dep="checkedFixture", kind="THEOREM", value="checkedFixture"):
            a=node(n, MODULE, "THEOREM");a["value_refs"]=[value]
            b=node(dep,origin,kind)
            graph.write_text("\n".join(json.dumps(v) for v in [a,b,{
                "schema":"STEP4_DEPENDENCY_CLOSURE_V1","count":2,"roots":roots}])+"\n")
            return checked_graph(graph,roots)
        require(case()["declarations"]==2,"control positive failed")
        reject(lambda: case(origin="Zeta23.Other"), "unapproved closure origin")
        reject(lambda: case(kind="AXIOM"), "unapproved closure axiom")
        reject(lambda: case(value="missing"), "open dependency edge")
        reject(lambda: case(dep="RiemannHypothesis",value="RiemannHypothesis"), "forbidden dependency")
    write(out/"qmatrix-controls.json",{"registered_roots":3,"positive_graph":True,
          "negative_cases":["missing root","wrong frozen type","forbidden origin","unapproved axiom","open edge","forbidden declaration"]})


def object_path(stage, source):
    return stage/".lake/build/lib/lean"/Path(source).with_suffix(".olean")


def bindings(stage, out):
    context=load(out/"successor-inputs.json")
    require(replay.revision("HEAD")==SOURCE and replay.revision(SOURCE+"^{tree}")==TREE,"wrong source checkout")
    require((context["head"],context["tree"],context["epoch"],context["scope"],context["purpose"])==
            (SOURCE,TREE,"generic","original","independent-repeat"),"wrong stage identity")
    require(context["expected_type_sources"]["MatrixExpected"]==FROZEN,"wrong staged expected origin")
    require(oid(stage/CANDIDATE)==CANDIDATE_BLOB and oid(stage/FIXTURE)==FIXTURE_BLOB,"source identity differs")
    require((stage/CANDIDATE).read_text().splitlines()[0]=="import Mathlib" and
            re.findall(r"(?m)^import\s+(\S+)\s*$",(stage/CANDIDATE).read_text())==["Mathlib"],
            "unexpected project import")
    require(replay.tracked_inventory(stage)==load(out/"stage-inventory.json"),"stage changed")
    return {"source":SOURCE,"tree":TREE,"wrapper":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
            "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"job":os.environ["GITHUB_JOB"],
            "fixture_freeze":FROZEN,"candidate_blob":CANDIDATE_BLOB,"fixture_blob":FIXTURE_BLOB,
            "source_identity_sha256":digest(out/"source-identity.json"),
            "stage_inventory_sha256":digest(out/"stage-inventory.json"),
            "successor_inputs_sha256":digest(out/"successor-inputs.json")}


def stock(stage,out):
    rows=selected()
    binding=bindings(stage,out)
    controls(out)
    run=lambda cmd,name: log_run(stage,out,cmd,name)
    require(run(["lake","env","lean","--version"],"lean-version"),"pinned Lean unavailable")
    profile=replay.direct_elaboration_profile("generic",(stage/"lakefile.toml").read_bytes())
    for src in (FIXTURE,CANDIDATE):
        obj=object_path(stage,src)
        obj.parent.mkdir(parents=True,exist_ok=True)
        require(run(["lake","env","lean",*replay.direct_elaboration_args(src,profile),"-o",str(obj),src],
                    "module-"+Path(src).stem),"source failed to compile: "+src)
    proofs=[]
    for row in rows:
        unit,name=row["unit_id"],row["root"]; want=expected(unit)
        text=f"import Lean\nimport Step4PR333Expected.MatrixExpected\nimport {MODULE}\n"
        path=out/(unit+"-stock.lean")
        path.write_text(text+f"example : {want} := @{name}\n"+challenge(name,want)+f"\n#print axioms {name}\n")
        require(run(["lake","env","lean",str(path)],unit+"-stock"),"stock challenge failed for "+unit)
        log=out/(unit+"-stock.log");result=log.read_text();axioms=parse_axiom_report(name,result)
        require(result.count(MARKER)==1 and axioms is not None,"wrong type or axiom receipt: "+unit)
        proofs.append({"unit":unit,"root":name,"expected":want,"stock_axioms":sorted(axioms),
                       "stock_rigid_type":True,"stock_challenge_sha256":digest(path),"stock_log_sha256":digest(log)})
    negative=out/"wrong-expected.lean"
    negative.write_text(text+challenge(ROOTS["S4.Q01"],expected("S4.Q02")))
    require(not run(["lake","env","lean",str(negative)],"wrong-expected"),"wrong frozen type accepted")
    require("M27 exact elaborated type mismatch" in (out/"wrong-expected.log").read_text(),"wrong failure in type control")
    binding.update({"candidate_olean_sha256":digest(object_path(stage,CANDIDATE)),
                    "fixture_olean_sha256":digest(object_path(stage,FIXTURE)),"roots":proofs})
    write(out/"qmatrix-stock.json",binding)

def closure_check(stage,out):
    rows=selected();before=load(out/"qmatrix-stock.json")
    binding=bindings(stage,out)
    for key,value in binding.items():
        require(before[key]==value,"stock changed: "+key)
    require(before["candidate_olean_sha256"]==digest(object_path(stage,CANDIDATE)) and
            before["fixture_olean_sha256"]==digest(object_path(stage,FIXTURE)),"stock object changed")
    roots=sorted((r["root"], MODULE) for r in rows)
    summary=closure.audit_scope(stage,out,rows,
              lambda cmd,name:log_run(stage,out,cmd,name),MODULE,roots)
    graph=out/"dependency-closure.jsonl"
    checked_graph(graph,roots)
    refs={}
    with graph.open() as stream:
        for line in stream:
            row=json.loads(line)
            if "name" in row:
                refs[row["name"]]=set().union(*(row[k] for k in closure.CHANNELS))
    for entry in before["roots"]:
        name=entry["root"]; reachable=set();pending=[name]
        while pending:
            cur=pending.pop()
            if cur not in reachable:
                reachable.add(cur);pending.extend(refs[cur]-reachable)
        path=out/(entry["unit"]+"-closure.jsonl")
        with graph.open() as source, path.open("w") as target:
            for line in source:
                if json.loads(line).get("name") in reachable:
                    target.write(line)
            target.write(json.dumps({"schema":"STEP4_DEPENDENCY_CLOSURE_V1","count":len(reachable),
                                     "roots":[[name,MODULE]]})+"\n")
        receipt=checked_graph(path,[(name,MODULE)])
        require(receipt["roots"]==[{"name":name,"module":MODULE,"declarations":len(reachable)}],
                "root closure denominator differs")
        entry["closure"]=receipt
    before.update({"union_closure":summary,"stock_sha256":digest(out/"qmatrix-stock.json")})
    write(out/"qmatrix-closures.json",before)


def finish(stage,out):
    result=load(out/"qmatrix-closures.json")
    for key,value in bindings(stage,out).items():
        require(result[key]==value,"alternate changed bound source: "+key)
    require(result["stock_sha256"]==digest(out/"qmatrix-stock.json") and
            result["candidate_olean_sha256"]==digest(object_path(stage,CANDIDATE)) and
            result["fixture_olean_sha256"]==digest(object_path(stage,FIXTURE)) and
            result["union_closure"]["closure_sha256"]==digest(out/"dependency-closure.jsonl"),"alternate inputs differ")
    require((out/"lean4lean-pins.txt").read_text().splitlines()==[
        "5518bf83860bab48e8d53f1f447cdd6c50c30c3f","f6dc8afe8c916c03f89fe94a4ae7150da28f9e37",
        "76e1c118b0700b4ceafe99532e887d6431625e1a"],"checker pins changed")
    log=out/"lean4lean-qmatrix.log"
    lines=log.read_text().splitlines()
    markers=[s for s in lines if s.startswith("QMATRIX_FRESH ")]
    require(len(markers)==len(ROOTS),"incorrect count of alternate successes")
    for row in result["roots"]:
        u,name=row["unit"],row["root"]
        matches=[m for line in markers if (m:=re.fullmatch(r"QMATRIX_FRESH "+re.escape(name)+r" ([1-9][0-9]*)",line))]
        require(len(matches)==1 and row["closure"]["closure_sha256"]==digest(out/(u+"-closure.jsonl")),
                "alternate root or closure differs: "+u)
        require(row["stock_log_sha256"]==digest(out/(u+"-stock.log")) and
                row["stock_challenge_sha256"]==digest(out/(u+"-stock.lean")),"bound stock receipt differs")
        row["lean4lean_declarations"]=int(matches[0].group(1))
    result.update({"qualification":"THREE_EXACT_ROOTS_ONLY","release_accepted":False,
                   "lean4lean_log_sha256":digest(log),"checker_pins_sha256":digest(out/"lean4lean-pins.txt")})
    write(out/"qmatrix-qualified.json",result)
    print("QMATRIX_QUALIFIED S4.Q01 S4.Q02 S4.Q03",flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=["controls","stock","closure","finish"])
    parser.add_argument("stage",type=Path);parser.add_argument("receipt",type=Path)
    args=parser.parse_args(); out=args.receipt.resolve();out.mkdir(parents=True,exist_ok=True)
    if args.mode=="controls": controls(out)
    else: {"stock":stock,"closure":closure_check,"finish":finish}[args.mode](args.stage.resolve(),out)
