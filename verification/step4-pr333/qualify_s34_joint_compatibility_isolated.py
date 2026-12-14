"""Check three additive S34 conditional joins on an unchanged compact baseline.

This gate establishes stock/type/axiom evidence only. Full dependency closure,
independent repeat and alternate kernels remain separate, unexecuted gates.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import traceback

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
BASE = "35de178dbbca5700ec884f368ec7849075a296fe"
TREE = "d5de256b4896caeb40e51479943992fd6701e4c7"
FREEZE = "5793b631385bc572190119453e1bfef29d4703e1"
FIXTURE_BLOB = "fb99ae6cd123bb939c4eb4deea38ab2530331893"
SOURCE = "Zeta23Arithmetic/Research/Step4Compression/S34/JointReceiptCompatibility.lean"
FIXTURE = "verification/step4-pr333/expected/JointReceiptCompatibilityExpected.lean"
PREFIX = "Zeta23Arithmetic.Research.Step4Compression.S34."
MODULE = PREFIX + "JointReceiptCompatibility"
FMODULE = "Step4PR333Expected.JointReceiptCompatibilityExpected"
FPREFIX = "Step4PR333Expected.JointReceiptCompatibility."
ROWS = [
    ("joint_defect_completion_of_tagged_row_pos_eighth", "DefectEighth"),
    ("joint_paired_lower_of_tagged_row_pos", "PairedLower"),
    ("joint_short_completion_compatibility", "SourceCompatibility"),
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def qualify(base_repo, stage, receipts):
    out = receipts / "compatibility"
    out.mkdir(parents=True, exist_ok=True)
    require(git(base_repo, "rev-parse", "HEAD").decode().strip() == BASE, "wrong baseline commit")
    require(git(base_repo, "rev-parse", "HEAD^{tree}").decode().strip() == TREE, "wrong baseline tree")
    require(not git(base_repo, "status", "--porcelain", "--untracked-files=no").strip(), "dirty baseline")
    head = git(REPO, "rev-parse", "HEAD").decode().strip()
    require(not os.getenv("GITHUB_SHA") or head == os.environ["GITHUB_SHA"], "wrong candidate run head")
    require(not git(REPO, "status", "--porcelain", "--untracked-files=no").strip(), "dirty candidate checkout")

    # Import the unchanged baseline's reviewed staging and exact-type helpers.
    sys.path.insert(0, str(base_repo / "verification/step4-pr333"))
    from s3_direct import build_module, run, save
    from replay_successor import tracked_inventory, direct_elaboration_args, direct_elaboration_profile
    from qualify_shared import toolchain
    from intake_successor import challenge, MARKER
    from m36_policy import parse_axiom_report
    recorded = json.loads((receipts / "baseline/s3-source.json").read_bytes())
    before = tracked_inventory(stage)
    require(recorded["head"] == BASE and recorded["tree"] == TREE and recorded["sources"] == before,
            "baseline stage differs from its authenticated source receipt")
    require(not any((stage / ".lake/build").rglob("*.olean")), "inherited project proof objects")

    fixture = git(REPO, "show", FREEZE + ":" + FIXTURE)
    require(blob(fixture) == FIXTURE_BLOB and fixture == (REPO / FIXTURE).read_bytes(), "fixture differs from freeze")
    require(not git(REPO, "ls-tree", FREEZE, "--", SOURCE).strip(), "candidate preceded independent fixture")
    compatibility_path = HERE / "integration-20261209/geometry/fixture_compatibility.py"
    compatibility_source = compatibility_path.read_bytes()
    compatibility_rel = compatibility_path.relative_to(REPO).as_posix()
    require(compatibility_source == git(REPO, "show", "HEAD:" + compatibility_rel),
            "fixture compatibility helper differs from committed source")
    compatibility_spec = importlib.util.spec_from_file_location("s34_isolated_fixture_compatibility", compatibility_path)
    require(compatibility_spec is not None and compatibility_spec.loader is not None,
            "fixture compatibility helper cannot load")
    compatibility = importlib.util.module_from_spec(compatibility_spec)
    compatibility_spec.loader.exec_module(compatibility)
    fixture, fixture_compatibility = compatibility.materialize(FIXTURE, fixture)
    source = (REPO / SOURCE).read_bytes()
    require(source == git(REPO, "show", "HEAD:" + SOURCE), "candidate working source differs")
    target_fixture = FMODULE.replace(".", "/") + ".lean"
    overlay = {SOURCE: source, target_fixture: fixture}
    for path, data in overlay.items():
        dest = stage / path
        require(path not in before and not dest.exists(), "overlay would replace baseline source: " + path)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    expected_inventory = {**before, **{p: hashlib.sha256(b).hexdigest() for p, b in overlay.items()}}
    require(tracked_inventory(stage) == expected_inventory, "unexpected overlay delta")
    identity = {
        "baseline_head": BASE, "baseline_tree": TREE, "candidate_head": head,
        "candidate_tree": git(REPO, "rev-parse", "HEAD^{tree}").decode().strip(),
        "fixture_freeze": FREEZE, "fixture_blob": FIXTURE_BLOB,
        "fixture_compatibility": {FIXTURE: fixture_compatibility},
        "fixture_compatibility_helper": {"path": compatibility_rel,
            "sha256": hashlib.sha256(compatibility_source).hexdigest(), "git_blob": blob(compatibility_source)},
        "baseline_receipt_sha256": sha(receipts / "baseline/s3-source.json"),
        "added_sources": {p: {"sha256": hashlib.sha256(b).hexdigest(), "git_blob": blob(b)} for p, b in overlay.items()},
        "gate_sha256": sha(Path(__file__)),
        "workflow_sha256": hashlib.sha256(git(REPO, "show", "HEAD:.github/workflows/step4-s34-joint-compatibility-isolated.yml")).hexdigest(),
        "run_id": os.getenv("GITHUB_RUN_ID"),
        "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"), "supplier_promotions": 0,
        "original_contract_discharge": [],
    }
    save(out / "source-overlay.json", identity)

    # Reuse the additive scalar gate's independent binder-info comparison.
    binder_path = REPO / "verification/step4-pr333/qualify_s34_joint_budget_isolated.py"
    require(binder_path.read_bytes() == git(REPO, "show", "HEAD:" + str(binder_path.relative_to(REPO))),
            "binder checker differs from committed source")
    spec = importlib.util.spec_from_file_location("s34_scalar_gate_for_binders", binder_path)
    require(spec is not None and spec.loader is not None, "binder helper cannot load")
    binder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(binder)
    identity["binder_checker_sha256"] = sha(binder_path)
    save(out / "source-overlay.json", identity)

    compiler = toolchain(stage, out)
    build_module(stage, out, MODULE)
    profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
    fixture_obj = stage / ".lake/build/lib/lean" / Path(target_fixture).with_suffix(".olean")
    fixture_obj.parent.mkdir(parents=True, exist_ok=True)
    require(not fixture_obj.exists(), "stale expected-type object")
    run(stage, out, "compile-independent-fixture", ["lake", "env", "lean",
        *direct_elaboration_args(target_fixture, profile), "-o", str(fixture_obj), target_fixture])
    probe = out / "ExactTypes.lean"
    text = "import Lean\nimport " + MODULE + "\nimport " + FMODULE + "\n" + binder.BINDERS
    for name, target in ROWS:
        root, expected = PREFIX + name, FPREFIX + target
        text += "\nexample : " + expected + " := @" + root + "\n"
        text += challenge(root, expected) + binder.binder_check(root, expected)
        text += "\nset_option pp.universes false\n#print axioms " + root + "\n"
    probe.write_text(text)
    log = run(stage, out, "exact-types-binders-axioms", ["lake", "env", "lean", str(probe)]).read_text()
    require(log.count(MARKER) == len(ROWS) and log.count("S34_BINDER_SIGNATURE_PASS ") == len(ROWS),
            "missing exact-type or binder comparison")
    axioms = {PREFIX + name: parse_axiom_report(PREFIX + name, log) for name, _ in ROWS}
    require(all(value is not None for value in axioms.values()), "unapproved or missing axiom report")
    require(tracked_inventory(stage) == expected_inventory, "stage source drift during compilation")
    objects = {}
    for module in (MODULE, FMODULE):
        path = stage / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
        require(path.exists(), "missing compiled object: " + module)
        objects[module] = sha(path)
    save(out / "stock.json", {**identity, "compiler": compiler,
        "mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679", "object_sha256": objects,
        "axioms": axioms, "stock": "PASS", "exact_types": "PASS", "binder_signatures": "PASS",
        "scope": "THREE_NEW_CONDITIONAL_SOURCE_JOINS_ONLY", "dependency_closure": "NOT_RUN",
        "independent_repeat": "NOT_RUN", "alternate_kernel": "NOT_RUN", "scientific_admission": False})
    print("PASS: three conditional source joins; closure and alternate kernels NOT_RUN", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline_repo", type=Path)
    parser.add_argument("stage", type=Path)
    parser.add_argument("receipts", type=Path)
    args = parser.parse_args()
    try:
        qualify(args.baseline_repo.resolve(), args.stage.resolve(), args.receipts.resolve())
    except Exception:
        out = args.receipts / "compatibility"
        out.mkdir(parents=True, exist_ok=True)
        (out / "failure.txt").write_text(traceback.format_exc())
        raise
