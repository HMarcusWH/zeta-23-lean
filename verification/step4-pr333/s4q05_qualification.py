"""Bind a single compact S4.Q05 replay and compiler closure to its sealed source."""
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

SOURCE = "669c6a05ca0ae90de57dd7b31621e16f220611dd"
TREE = "3e32ecd980be6e6ef0c8df327a35682e96355a18"
POLICY = "1d02b8a456e0eee50e83f6138e72525fcc76ae0c45a59bef4d6fe36019d99b1c"
PREVIOUS_SOURCE = "a57a2a3b257025e154ee77ca219aff782bb6de00"
PREVIOUS_SOURCE_BLOB = "d7afdd75b72cacf0af892739e4a8bf4d0378c34c"
MODULE = "Zeta23Arithmetic.Research.Step4Compression.S4Q.ActualHeight"
ROOT = "Zeta23Arithmetic.Research.Step4Compression.S4Q.heightLe_volume_rows_of_quotient_receipt"
EXPECTED = "Step4PR333Expected.QuotientHeight.Height"
FIXTURE = "Step4PR333Expected/QuotientHeightExpected.lean"
ORIGIN = "6b2e219f8984022e64e4c7126b36cc64a80ae158"
FIXTURE_BLOB = "ebffd041f3224f668887595f2e6f385ccde909b2"
SOURCE_BLOB = "9e6ab4b194cd82a3da389540edec2b381dc1168e"
CONE = "6ab1d4ca814f06d0bac0cd8b592741ce2d669940397fd95444cec5f9313e2aed"
SCOPE = "s4q05-root-qualification"
HARNESS = {
    ".github/workflows/step4-s4q05-closure-nanoda.yml",
    "verification/step4-pr333/closure_successor.py",
    "verification/step4-pr333/Step4Closure.lean",
    "verification/step4-pr333/replay_successor.py",
    "verification/step4-pr333/s4q05_alternate.sh",
    "verification/step4-pr333/s4q05_qualification.py",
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
    # Reconstruct the previously reviewed cone with only the exact old height
    # bytes, rejecting any change in the other 796 reviewed project modules.
    relative = MODULE.replace(".", "/") + ".lean"
    old = subprocess.check_output(["git", "--no-replace-objects", "-C", str(REPO),
                                   "show", f"{PREVIOUS_SOURCE}:{relative}"])
    current = (stage / relative).read_bytes()
    require(git("merge-base", PREVIOUS_SOURCE, SOURCE) == PREVIOUS_SOURCE
            and git("rev-parse", PREVIOUS_SOURCE+":"+relative) == PREVIOUS_SOURCE_BLOB
            and git("rev-parse", SOURCE+":"+relative) == SOURCE_BLOB
            and git("hash-object",str(stage/relative)) == SOURCE_BLOB,
            "S4.Q05 repaired module does not match the reviewed successor")
    require(list(import_modules(old.decode("utf-8"))) ==
            list(import_modules(current.decode("utf-8"))),
            "S4.Q05 repaired module imports changed")
    historical = dict(found)
    historical[MODULE] = sha256(old).hexdigest()
    previous_digest = sha256(json.dumps(historical, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(len(found) == 797 and previous_digest == CONE,
            "S4.Q05 reviewed retained transitive project sources differ")
    digest = sha256(json.dumps(found, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    return set(found), digest

def binding():
    head = git("rev-parse", "HEAD")
    require(head == os.environ["GITHUB_SHA"] and git("show","-s","--format=%P",head) == SOURCE,
            "diagnostic is not the sole child of the frozen sealed source")
    require(set(git("diff", "--name-only", SOURCE, head).splitlines()) == HARNESS,
            "S4.Q05 diagnostic touches an unreviewed path")
    report = step4_scope.inspect(REPO, SOURCE)
    require(report["checked_tree"] == TREE and report["path_policy"] == POLICY
            and not report["step4_proof_acceptance"], "sealed source identity differs")
    return {"unit":"S4.Q05", "root":ROOT, "expected":EXPECTED, "source_head":SOURCE,
            "source_tree":TREE, "path_policy":POLICY, "diagnostic_head":head,
            "diagnostic_tree":git("rev-parse",head+"^{tree}"), "proof_authority":False,
            "run_id":os.environ["GITHUB_RUN_ID"], "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
            "job":os.environ["GITHUB_JOB"]}

def check_arithmetic_inputs(graph):
    required = {
        ("Zeta23Arithmetic.New.Heights.OneDeterminant", "one_determinant"),
        ("Zeta23Arithmetic.Lib.Adelic.CuspForms.LevelForms", "norm_map_det_gram_le"),
    }
    # This diagnostic conservatively excludes legacy proofs from these families.
    # A rejected helper requires declaration-level review against the frozen contract.
    forbidden = ("Zeta23Arithmetic.New.Endgame.", "Zeta23Arithmetic.New.Filling.")
    witnessed = {}
    with graph.open(encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            if row.get("kind") not in {"THEOREM", "OPAQUE", "AXIOM"}:
                continue
            origin = row["module"]
            require(not origin.startswith(forbidden) and origin != "Zeta23Arithmetic.New.ArithmeticOnly",
                    f"S4.Q05 depends on excluded endgame, filling or terminal proof {row['name']} from {origin}")
            if row["kind"] == "THEOREM":
                key = (origin, row["name"].rsplit(".", 1)[-1])
                if key in required:
                    require(key not in witnessed, "ambiguous S4.Q05 arithmetic input")
                    witnessed[key] = row["name"]
    require(set(witnessed) == required, "S4.Q05 one-determinant or Gram conversion missing")
    return sorted(witnessed.values())

def qualify(stage, receipt):
    identity = binding()
    require(load(receipt / "s4q05-source.json") == identity, "S4.Q05 run identity differs")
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
            ("S4.Q05",ROOT,EXPECTED,ORIGIN,SOURCE_BLOB,"STOCK_TYPE_AND_AXIOM_PASS_PROVISIONAL")
            and row["candidate_build"] is True and row["expected_build"] is True
            and row["exact_type_check"] == "PASS_PROVISIONAL" and row["owner"] == "s4q"
            and row["proof_authority"] is False, "frozen stock proof failed")
    path = MODULE.replace(".", "/") + ".lean"
    require(git("hash-object",str(stage/path)) == SOURCE_BLOB
            and git("hash-object",str(stage/FIXTURE)) == FIXTURE_BLOB
            and git("rev-parse",ORIGIN+":verification/step4-pr333/expected/QuotientHeightExpected.lean") == FIXTURE_BLOB,
            "staged source or independently frozen statement differs")
    require(load(receipt/"stage-inventory.json") == tracked_inventory(stage), "stage changed after stock replay")
    origins, reviewed_digest = project_origins(stage)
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
    save(receipt/"s4q05-dependency-closure.json", dict(identity, **result,
         schema="STEP4_S4Q05_CONDITIONAL_CLOSURE_DIAGNOSTIC_V1",
         required_arithmetic_inputs=witnessed, excludes_project_stock_rh=True,
         diagnostic_legacy_proof_origins_excluded=["Zeta23Arithmetic.New.Endgame.*",
              "Zeta23Arithmetic.New.Filling.*", "Zeta23Arithmetic.New.ArithmeticOnly"],
         reviewed_project_source_sha256=reviewed_digest,
         previous_reviewed_project_source_sha256=CONE,
         previous_reviewed_source=PREVIOUS_SOURCE,
         direct_replay_max_heartbeats=4000000, public_height_max_heartbeats=8000000,
         expected_source_commit=ORIGIN, expected_blob=FIXTURE_BLOB,
         compiled_fixture_sha256=file_hash(fixture_object), frozen_fixture_sha256=file_hash(stage/FIXTURE),
         stock_receipt_sha256=file_hash(receipt/"replay.json")))

def check_compiler_canary(stage, receipt):
    """Require the pinned exporter to inspect a transitive synthetic arithmetic proof."""
    out = receipt / "s4q05-exporter-canary"
    (out / "Zeta23Arithmetic").mkdir(parents=True)
    exporter = REPO / "verification/step4-pr333/Step4Closure.lean"
    def compile_lean(path, label, root, object_path=None):
        command = ["lake", "env", "bash", "-c",
                   'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j1 "$@"',
                   "s4q05", str(out), f"--root={root}"]
        if object_path is not None:
            command.extend(["-o", str(object_path)])
        command.append(str(path))
        log = out / f"{label}.log"
        with log.open("xb") as stream:
            result = subprocess.run(command, cwd=stage, stdout=stream, stderr=subprocess.STDOUT)
        return result.returncode, log
    code, _ = compile_lean(exporter, "build-exporter", exporter.parent, out / "Step4Closure.olean")
    require(code == 0, "S4.Q05 pinned exporter did not compile")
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
    require(code == 0, "S4.Q05 synthetic checker fixture did not compile")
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
            require(code == 0 and graph.is_file(), "S4.Q05 exporter rejected the positive control")
        else:
            require(code != 0 and "Unconditional arithmetic stock RH dependency Zeta23Arithmetic.QualificationProbe.oldRH"
                    in log.read_text(encoding="utf-8"), "S4.Q05 exporter missed the forbidden synthetic dependency")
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
        save(args.receipt/"s4q05-source.json",binding())
    elif args.action=="canary":
        check_compiler_canary(args.stage.resolve(),args.receipt.resolve())
    else:
        qualify(args.stage.resolve(),args.receipt.resolve())

if __name__=="__main__":
    main()
