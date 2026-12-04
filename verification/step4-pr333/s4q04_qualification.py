"""Bind a single compact S4.Q04 replay and compiler closure to its sealed source."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

from closure_successor import audit_scope, outputs, sha256 as file_hash
from m36_policy import require
from replay_successor import tracked_inventory

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from research.RHRC.integration.documentation_combined import step4_scope
from research.RHRC.tools.lean_imports import import_modules

SOURCE = "f105599ecd915326a9c17f2c4857e029aef58392"
TREE = "bf3d1a83e9da64c9de62d86eaecaf39baaf087d9"
POLICY = "ff5020c87aadb413110c2f2a771f2005be27d8bab1e23c97f35b029797af33f8"
MODULE = "Zeta23Arithmetic.Research.Step4Compression.S4Q.ActualCovolume"
ROOT = "Zeta23Arithmetic.Research.Step4Compression.S4Q.covolumeSq_append_le_of_quotient"
EXPECTED = "Step4PR333Expected.QuotientSource.AppendCovolume"
FIXTURE = "Step4PR333Expected/QuotientSourceExpected.lean"
ORIGIN = "b3ed0273ca2acca63958e2da1cf5874875ad0ea7"
FIXTURE_BLOB = "b1ffb2bed11a4c03f3843d53e6197d5c80d09369"
SOURCE_BLOB = "39ec3422ad7052bba1fa0732234aeb4ef16b909f"
CONE = "e3409d0bd6508f12f1b2b803df3e359559e92e44455570872d6c8772b7dd22b2"
SCOPE = "s4q04-root-qualification"
HARNESS = {
    ".github/workflows/step4-s4q04-closure-nanoda.yml",
    "verification/step4-pr333/closure_successor.py",
    "verification/step4-pr333/Step4Closure.lean",
    "verification/step4-pr333/replay_successor.py",
    "verification/step4-pr333/s4q04_alternate.sh",
    "verification/step4-pr333/s4q04_qualification.py",
}

def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(REPO), *args], text=True).strip()

def load(path):
    return json.loads(path.read_bytes())

def save(path, value):
    with path.open("x", encoding="utf-8") as out:
        json.dump(value, out, indent=2, sort_keys=True)
        out.write("\n")

def project_origins(stage):
    pending = [MODULE]
    found = {}
    while pending:
        origin = pending.pop()
        if origin in found:
            continue
        path = stage / (origin.replace(".", "/") + ".lean")
        data = path.read_bytes()
        found[origin] = sha256(data).hexdigest()
        pending.extend(name for name in import_modules(data.decode("utf-8"))
                       if name.split(".", 1)[0] in {"Zeta23", "Zeta23Arithmetic", "Zeta23WindowArithmetic"})
    digest = sha256(json.dumps(found, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(len(found) == 796 and digest == CONE, "S4.Q04 reviewed transitive project sources differ")
    return set(found)

def binding():
    head = git("rev-parse", "HEAD")
    require(head == os.environ["GITHUB_SHA"] and git("show","-s","--format=%P",head) == SOURCE,
            "diagnostic is not the sole child of the frozen sealed source")
    require(set(git("diff", "--name-only", SOURCE, head).splitlines()) == HARNESS,
            "S4.Q04 diagnostic touches an unreviewed path")
    report = step4_scope.inspect(REPO, SOURCE)
    require(report["checked_tree"] == TREE and report["path_policy"] == POLICY
            and not report["step4_proof_acceptance"], "sealed source identity differs")
    return {"unit":"S4.Q04", "root":ROOT, "expected":EXPECTED, "source_head":SOURCE,
            "source_tree":TREE, "path_policy":POLICY, "diagnostic_head":head,
            "diagnostic_tree":git("rev-parse",head+"^{tree}"), "proof_authority":False,
            "run_id":os.environ["GITHUB_RUN_ID"], "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
            "job":os.environ["GITHUB_JOB"]}

def check_arithmetic_inputs(graph):
    # Q04 calls the algebraic Schur helper; the stronger independent Q01 contract
    # and Q02 each require separate frozen generic checks.
    required = {
        ("Zeta23Arithmetic.Research.Step4Compression.S4Q.QuotientCovolume",
         "gram_block_schur_quotient_det_algebraic"),
        ("Zeta23Arithmetic.Research.Step4Compression.S4Q.QuotientCovolume",
         "psd_gram_singular_prefix_det_zero"),
        ("Zeta23Arithmetic.Lib.Adelic.CuspForms.LevelForms", "norm_map_det_gram_le"),
    }
    forbidden = ("Zeta23Arithmetic.New.Endgame.", "Zeta23Arithmetic.New.Filling.")
    witnessed = {}
    with graph.open(encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            if row.get("kind") not in {"THEOREM", "OPAQUE", "AXIOM"}:
                continue
            origin = row["module"]
            require(not origin.startswith(forbidden) and origin != "Zeta23Arithmetic.New.ArithmeticOnly",
                    f"S4.Q04 depends on excluded endgame, filling or terminal proof {row['name']} from {origin}")
            if row["kind"] == "THEOREM":
                key = (origin, row["name"].rsplit(".", 1)[-1])
                if key in required:
                    require(key not in witnessed, "ambiguous S4.Q04 arithmetic input")
                    witnessed[key] = row["name"]
    require(set(witnessed) == required, "S4.Q04 Schur, singular Gram, or level-form conversion dependency missing")
    return sorted(witnessed.values())

def qualify(stage, receipt):
    identity = binding()
    require(load(receipt / "s4q04-source.json") == identity, "S4.Q04 run identity differs")
    replay = load(receipt / "replay.json")
    require((replay["head"], replay["tree"], replay["epoch"], replay["scope"], replay["purpose"])
            == (identity["diagnostic_head"],identity["diagnostic_tree"],"compact",SCOPE,"stock"),
            "wrong stock replay identity")
    require(replay["rigid_expected_type"] is True and replay["scope_denominator"] == 1
            and replay["definition_denominator"] == 0 and replay["proof_authority"] is False
            and len(replay["roots"]) == 1, "wrong stock denominator")
    row = replay["roots"][0]
    require((row["unit"],row["root"],row["expected_name"],row["expected_source_commit"],
             row["candidate_source_blob"],row["status"]) ==
            ("S4.Q04",ROOT,EXPECTED,ORIGIN,SOURCE_BLOB,"STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL")
            and row["candidate_build"] is True and row["expected_build"] is True
            and row["exact_type_check"] == "PASS_PROVISIONAL" and row["owner"] == "s4q"
            and row["proof_authority"] is False, "frozen stock proof failed")
    path = MODULE.replace(".", "/") + ".lean"
    require(git("hash-object",str(stage/path)) == SOURCE_BLOB
            and git("hash-object",str(stage/FIXTURE)) == FIXTURE_BLOB
            and git("rev-parse",ORIGIN+":verification/step4-pr333/expected/QuotientSourceExpected.lean") == FIXTURE_BLOB,
            "staged source or independently frozen statement differs")
    require(load(receipt/"stage-inventory.json") == tracked_inventory(stage), "stage changed after stock replay")
    origins = project_origins(stage)
    def logrun(command, name):
        with (receipt/(name+".log")).open("xb") as log:
            return subprocess.run(command,cwd=stage,stdout=log,stderr=subprocess.STDOUT).returncode == 0
    result = audit_scope(stage,receipt,[{"root":ROOT,"file":path}],logrun,MODULE,[(ROOT,MODULE)],
                         additional_project_modules=origins, exclude_arithmetic_rh=True)
    require(result["roots"][0]["name"] == ROOT and ROOT in result["project_declarations"],"wrong compiler root")
    verified = outputs(receipt/"dependency-closure.jsonl",[(ROOT,MODULE)],additional_project_modules=origins)
    require(all(result[k] == v for k,v in verified.items()),"compiler closure changed")
    witnessed = check_arithmetic_inputs(receipt / "dependency-closure.jsonl")
    fixture_object = stage/".lake/build/lib/lean"/Path(FIXTURE).with_suffix(".olean")
    save(receipt/"s4q04-dependency-closure.json", dict(identity, **result,
         schema="STEP4_S4Q04_CONDITIONAL_CLOSURE_DIAGNOSTIC_V1",
         required_arithmetic_inputs=witnessed, excludes_project_stock_rh=True,
         diagnostic_legacy_proof_origins_excluded=["Zeta23Arithmetic.New.Endgame.*",
              "Zeta23Arithmetic.New.Filling.*", "Zeta23Arithmetic.New.ArithmeticOnly"],
         reviewed_project_source_sha256=CONE,
         expected_source_commit=ORIGIN, expected_blob=FIXTURE_BLOB,
         compiled_fixture_sha256=file_hash(fixture_object), frozen_fixture_sha256=file_hash(stage/FIXTURE),
         stock_receipt_sha256=file_hash(receipt/"replay.json")))

def check_compiler_canary(stage, receipt):
    """Require the pinned exporter to inspect a transitive synthetic arithmetic proof."""
    out = receipt / "s4q04-exporter-canary"
    (out / "Zeta23Arithmetic").mkdir(parents=True)
    exporter = REPO / "verification/step4-pr333/Step4Closure.lean"
    def compile_lean(path, label, root, object_path=None):
        command = ["lake", "env", "bash", "-c",
                   'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j1 "$@"',
                   "s4q04", str(out), f"--root={root}"]
        if object_path is not None:
            command.extend(["-o", str(object_path)])
        command.append(str(path))
        log = out / f"{label}.log"
        with log.open("xb") as stream:
            result = subprocess.run(command, cwd=stage, stdout=stream, stderr=subprocess.STDOUT)
        return result.returncode, log
    code, _ = compile_lean(exporter, "build-exporter", exporter.parent, out / "Step4Closure.olean")
    require(code == 0, "S4.Q04 pinned exporter did not compile")
    fixture = out / "Zeta23Arithmetic/QualificationProbe.lean"
    fixture.write_text(
        "import Init\n"
        "def RiemannHypothesis : Prop := ∀ n : Nat, n = n\n"
        "namespace Zeta23Arithmetic.QualificationProbe\n"
        "theorem oldRH : RiemannHypothesis := fun _ => rfl\n"
        "theorem good (n : Nat) : n.succ = n.succ := rfl\n"
        "theorem usesOldRH (n : Nat) : n.succ = n.succ := oldRH n.succ\n"
        "end Zeta23Arithmetic.QualificationProbe\n", encoding="utf-8")
    code, _ = compile_lean(fixture, "build-fixture", out, fixture.with_suffix(".olean"))
    require(code == 0, "S4.Q04 synthetic checker fixture did not compile")
    for name in ("good","usesOldRH"):
        driver = out / f"{name}.lean"
        graph = out / f"{name}.jsonl"
        driver.write_text(
            "import Step4Closure\nimport Zeta23Arithmetic.QualificationProbe\n"
            "set_option maxHeartbeats 0 in\nrun_cmd do\n"
            f"  Step4Closure.exportClosure #[(`Zeta23Arithmetic.QualificationProbe.{name}, "
            f"`Zeta23Arithmetic.QualificationProbe)] {json.dumps(str(graph))} false true\n",encoding="utf-8")
        code, log = compile_lean(driver, name, out)
        if name == "good":
            require(code == 0 and graph.is_file(), "S4.Q04 exporter rejected the positive control")
        else:
            require(code != 0 and "Unconditional arithmetic stock RH dependency Zeta23Arithmetic.QualificationProbe.oldRH"
                    in log.read_text(encoding="utf-8"), "S4.Q04 exporter missed the forbidden synthetic dependency")
    save(out / "controls.json", {"positive":"accepted", "transitive_mock_RH":"rejected",
                                "exporter_sha256":file_hash(exporter),"proof_authority":False})

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=("identity","canary","closure"))
    parser.add_argument("stage",type=Path)
    parser.add_argument("receipt",type=Path)
    args=parser.parse_args()
    if args.action=="identity":
        args.receipt.mkdir(parents=True,exist_ok=True)
        save(args.receipt/"s4q04-source.json",binding())
    elif args.action=="canary":
        check_compiler_canary(args.stage.resolve(),args.receipt.resolve())
    else:
        qualify(args.stage.resolve(),args.receipt.resolve())

if __name__=="__main__":
    main()
