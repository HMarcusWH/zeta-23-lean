#!/usr/bin/env python3
"""Review-stock checks only for the S4Q common-prefix candidate in a fresh compact stage.

This consumes an independently prepared stage; it does not accept that stage,
replace an original qualification gate, audit declaration closure, or admit a
supplier. The optional stage receipt is recorded only as an uninterpreted digest.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


S4Q = "Zeta23Arithmetic.Research.Step4Compression.S4Q."
CONT = "Zeta23Arithmetic.Research.Step4Compression.Continuation."
DATA = S4Q + "CommonPrefixQuotientData"
COMMON = S4Q + "CommonPrefixQuotientReceipt"
TRACE = S4Q + "TraceCommonPrefixQuotientReceipt"
RELATIVE = CONT + "RelativePeriodCompletion"
CLEARING = CONT + "M55ExplicitClearing"
INVARIANT = CONT + "M55ActualInvariants"
SOURCES = (DATA, COMMON, TRACE, CLEARING, INVARIANT)
FIXTURE_MODULE = "Step4PR333Expected.CommonPrefixQuotientExpected"
FIXTURE_NAMESPACE = "Step4PR333Expected.CommonPrefixQuotient."
FIXTURE_PATH = "verification/step4-pr333/expected/CommonPrefixQuotientExpected.lean"
FIXTURE_FREEZE = "853493979792613cf2985664b76de3a96502e52c"
FIXTURE_BLOB = "3f83d8c14f0041434e5b29a9efc6034c554bd599"
DATA_BLOB = "d18f14f93b4cbc35df767428d08f2b11cd4a665b"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ROOTS = (
    ("fixed_prefix_receipt_of_relative_span", COMMON, "Fixed"),
    ("common_prefix_receipts_of_relative_spans", COMMON, "Common"),
    ("trace_common_prefix_quotient_receipts", TRACE, "Trace"),
)
AXIOM_ONLY = (
    ("Data.m55_step_clearer_ne_zero", CLEARING),
    ("Data.m55_step_clearer_dvd", CLEARING),
    ("Data.m55_local_invariant_supply", INVARIANT),
)
POLICIES = (
    "qualify_relative_period.py", "intake_gate.py", "intake_successor.py",
    "m36_policy.py", "replay_successor.py", "s3_direct.py",
)
PROJECT_PREFIXES = ("Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic.")
IMPORT_LINE = r"^(?:(?:public|private) )?import\s+([^\n]+)"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def lean_path(module):
    return Path(module.replace(".", "/") + ".lean")


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path, help="fresh, independently prepared compact stage")
    parser.add_argument("out", type=Path, help="new output directory; existing directories are refused")
    parser.add_argument("--repo", required=True, type=Path, help="source repository containing the requested head")
    parser.add_argument("--head", default="HEAD", help="candidate commit or ref, resolved once")
    parser.add_argument("--stage-receipt", type=Path, help="record digest only; confers no source-stage acceptance")
    parser.add_argument("--helper-first", action="store_true",
                        help="first build M55ExplicitClearing and save a separate two-lemma axiom-only receipt")
    args = parser.parse_args()
    repo, stage, out = args.repo.resolve(), args.stage.resolve(), args.out.resolve()
    require(stage.is_dir() and stage != repo, "Use a separate, prepared stage")
    require(not out.exists(), "Use a new output directory; old receipts are not reused")
    require(not os.environ.get("LEAN_PATH"), "Inherited LEAN_PATH could expose stale project objects")
    out.mkdir(parents=True)

    def git(*arguments):
        return subprocess.check_output(["git", "-C", str(repo), *map(str, arguments)])

    def blob_at(ref, path):
        return git("rev-parse", f"{ref}:{path}").decode().strip()

    def staged_identity(module):
        path = lean_path(module)
        data = (stage / path).read_bytes()
        actual = git("hash-object", "--no-filters", str(stage / path)).decode().strip()
        wanted = blob_at(head, path.as_posix())
        require(actual == wanted, f"Staged candidate differs from requested head: {path}")
        return {"blob": actual, "sha256": sha256(data)}

    head = git("rev-parse", "--verify", args.head + "^{commit}").decode().strip()
    git("merge-base", "--is-ancestor", FIXTURE_FREEZE, head)
    for path, frozen_blob in ((FIXTURE_PATH, FIXTURE_BLOB), (lean_path(DATA).as_posix(), DATA_BLOB)):
        require(blob_at(FIXTURE_FREEZE, path) == frozen_blob == blob_at(head, path),
                f"Independent frozen bytes changed: {path}")
        require(git("hash-object", "--no-filters", str(repo / path)).decode().strip() == frozen_blob,
                f"Working frozen file differs: {path}")
    for module in (COMMON, TRACE, CLEARING):
        require(not git("ls-tree", FIXTURE_FREEZE, "--", lean_path(module).as_posix()),
                f"New proof module preceded fixture freeze: {module}")
    sources = {lean_path(module).as_posix(): staged_identity(module) for module in SOURCES}
    fixture_bytes = git("cat-file", "blob", FIXTURE_BLOB)

    # Import the unchanged challenge, axiom parser and dependency builder.
    policy_dir = repo / "verification/step4-pr333"
    policy_hashes = {}
    for name in POLICIES:
        path = "verification/step4-pr333/" + name
        data = (repo / path).read_bytes()
        require(data == git("show", f"{head}:{path}") == git("show", f"{FIXTURE_FREEZE}:{path}"),
                f"Original qualification helper changed: {path}")
        policy_hashes[path] = sha256(data)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(policy_dir))
    from intake_successor import MARKER, challenge
    from m36_policy import parse_axiom_report
    from replay_successor import direct_elaboration_args, direct_elaboration_profile
    from s3_direct import build_module
    for module in tuple(sys.modules.values()):
        filename = getattr(module, "__file__", None)
        if filename and Path(filename).resolve().parent == policy_dir:
            path = Path(filename).resolve().relative_to(repo).as_posix()
            data = (repo / path).read_bytes()
            require(data == git("show", f"{head}:{path}"), f"Loaded helper differs from requested head: {path}")
            policy_hashes[path] = sha256(data)

    project_build = stage / ".lake/build"
    require(not project_build.is_symlink() and not any(path.is_symlink() for path in project_build.rglob("*")),
            "Project build directory may not hide inherited objects behind symlinks")
    stale = sorted(str(path.relative_to(stage)) for path in project_build.rglob("*")
                   if path.is_file() and (path.name.endswith(".olean") or ".olean." in path.name))
    require(not stale, f"Preexisting project Lean objects are forbidden: {stale[:10]}")
    config = {name: (stage / name).read_bytes() for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
    require(config["lean-toolchain"].decode().strip() == LEAN_TOOLCHAIN, "Wrong compiler epoch")
    manifest = json.loads(config["lake-manifest.json"])
    require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [MATHLIB_COMMIT],
            "Wrong Mathlib manifest revision")
    mathlib = stage / ".lake/packages/mathlib"
    require((mathlib / ".git").exists(), "This runner requires the attached Mathlib Git checkout")
    actual_mathlib = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    require(actual_mathlib == MATHLIB_COMMIT, "Attached Mathlib checkout differs from the pinned revision")
    subprocess.run(["git", "-C", str(mathlib), "diff", "--quiet", "HEAD", "--"], check=True)
    profile = direct_elaboration_profile("compact", config["lakefile.toml"])

    def cone(*roots):
        found = set()
        def visit(module):
            if module in found:
                return
            found.add(module)
            for line in re.findall(IMPORT_LINE, (stage / lean_path(module)).read_text(), re.M):
                for dep in line.split("--", 1)[0].split():
                    if dep.startswith(PROJECT_PREFIXES):
                        visit(dep)
        for root in roots:
            visit(root)
        return found

    before_fixture = cone(DATA, RELATIVE)
    require(not before_fixture.intersection({COMMON, TRACE, CLEARING, INVARIANT}),
            "Fixture prerequisite imports a new or modified proof body")
    production_cone = cone(TRACE)
    require(set(SOURCES).issubset(production_cone), "Actual trace import cone omits an intended candidate module")
    project_sources = {lean_path(module).as_posix(): sha256((stage / lean_path(module)).read_bytes())
                       for module in sorted(before_fixture | production_cone)}
    write_json(out / "staged-project-source-hashes.json", project_sources)
    identity = {
        "scope": "s4q-common-prefix-review-stock", "commit": head,
        "tree": git("rev-parse", head + "^{tree}").decode().strip(),
        "fixture_freeze": FIXTURE_FREEZE, "fixture_blob": FIXTURE_BLOB,
        "data_blob": DATA_BLOB, "sources": sources, "helper_sha256": policy_hashes,
        "runner_sha256": sha256(Path(__file__).read_bytes()),
        "compiler_commit_required": LEAN_COMMIT, "mathlib_manifest_revision": MATHLIB_COMMIT,
        "mathlib_checkout_revision": actual_mathlib, "mathlib_tracked_source_clean": True,
        "runtime_controls": {"LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS"),
                             "cpu_affinity": sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None},
        "configuration_sha256": {name: sha256(data) for name, data in config.items()},
        "preexisting_project_olean_count": 0,
        "stage_receipt_digest_only": (sha256(args.stage_receipt.read_bytes()) if args.stage_receipt else None),
        "stage_source_acceptance": False,
        "dependency_closure": "PENDING", "alternate_kernel": "PENDING",
        "independent_repeat": "PENDING", "independence": "PENDING",
        "proof_acceptance": False, "independent_arithmetic_supplier_admitted": False,
        "scientific_admission": False,
    }
    write_json(out / "review-preflight.json", identity)

    def verify_source_inputs():
        require(sources == {lean_path(m).as_posix(): staged_identity(m) for m in SOURCES},
                "Candidate bytes changed during replay")
        require(all((stage / p).read_bytes() == data for p, data in config.items()),
                "Stage configuration changed during replay")
        require(all(sha256((stage / p).read_bytes()) == digest for p, digest in project_sources.items()),
                "A staged project source changed during replay")

    def object_hashes(modules):
        objects = {}
        for module in sorted(modules):
            obj = stage / ".lake/build/lib/lean" / lean_path(module).with_suffix(".olean")
            require(obj.is_file(), f"No project object from this replay for {module}")
            for artifact in obj.parent.glob(obj.name + "*"):
                if artifact.is_file():
                    objects[artifact.relative_to(stage).as_posix()] = sha256(artifact.read_bytes())
        return objects

    def run(name, command):
        log = out / (name + ".log")
        print("START", name, flush=True)
        with log.open("wb") as handle:
            result = subprocess.run(list(map(str, command)), cwd=stage, stdout=handle, stderr=subprocess.STDOUT)
        report = log.read_text(encoding="utf-8", errors="replace")
        if result.returncode:
            raise RuntimeError(f"{name} exit {result.returncode}\n{report[-12000:]}")
        print("PASS", name, flush=True)
        return report

    version = run("compiler-version", ["lake", "env", "lean", "--version"]).strip()
    require(re.search(r"\bversion 4\.35\.0,", version), "Runtime Lean version is not exactly 4.35.0")
    compiler_commit = run("compiler-githash", ["lake", "env", "lean", "--githash"]).strip()
    require(compiler_commit == LEAN_COMMIT, "Runtime Lean commit differs from the frozen epoch")

    def check_axioms(root, module, label="axioms"):
        name = label + "-" + root
        probe = out / (name + ".lean")
        probe.write_text(f"import {module}\n#check @{root}\nset_option pp.universes false\n#print axioms {root}\n",
                         encoding="utf-8")
        report = run(name, ["lake", "env", "lean", probe])
        axioms = parse_axiom_report(root, report)
        require(axioms is not None, f"Axiom-only helper check failed: {root}")
        return {"root": root, "expected": None, "exact_type_checked": False,
                "independently_frozen_expected_type": False, "axioms": axioms}

    helper_first_receipt = None
    if args.helper_first:
        helper_logs = out / "helper-first-build"
        helper_logs.mkdir()
        build_module(stage, helper_logs, CLEARING)
        early_results = [check_axioms(root, module, "helper-first-axioms")
                         for root, module in AXIOM_ONLY if module == CLEARING]
        require(len(early_results) == 2, "Unexpected M55 helper-only check population")
        verify_source_inputs()
        helper_cone = cone(CLEARING)
        helper_objects = object_hashes(helper_cone)
        write_json(out / "helper-first-project-object-hashes.json", helper_objects)
        helper_first_receipt = "m55-explicit-clearing-review-stock-axioms-only.json"
        write_json(out / helper_first_receipt, {
            **identity, "scope": "s4q-m55-explicit-clearing-review-stock-axioms-only",
            "status": "M55_HELPER_STOCK_AXIOMS_ONLY_PASS", "compiler": version,
            "compiler_commit": compiler_commit, "axiom_only_results": early_results,
            "exact_type_checks_passed": 0, "axiom_only_checks_passed": 2,
            "independently_frozen_expected_type": False,
            "common_constructor_qualification": "PENDING", "constructor_checks_performed": 0,
            "project_source_count": len(helper_cone), "project_object_file_count": len(helper_objects),
            "log_sha256": {p.relative_to(out).as_posix(): sha256(p.read_bytes()) for p in sorted(out.rglob("*.log"))},
        })

    def elaborate(name, path):
        obj = stage / ".lake/build/lib/lean" / path.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(name, ["lake", "env", "lean", *direct_elaboration_args(path.as_posix(), profile), "-o", obj, path])

    # The frozen fixture precedes the three common-prefix constructor bodies.
    # The optional earlier M55 helper is excluded from its import cone above.
    # Separate log directories retain all repeated builds and axiom checks.
    for name, module in (("data-prerequisites", DATA), ("relative-prerequisites", RELATIVE)):
        directory = out / name
        directory.mkdir()
        build_module(stage, directory, module)
    staged_fixture = lean_path(FIXTURE_MODULE)
    destination = stage / staged_fixture
    require(not destination.exists() or destination.read_bytes() == fixture_bytes,
            "A different fixture already exists in the stage")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(fixture_bytes)
    elaborate("frozen-expected", staged_fixture)
    production_logs = out / "production-cone"
    production_logs.mkdir()
    build_module(stage, production_logs, TRACE)

    results = []
    for short, module, expected_short in ROOTS:
        root, expected = S4Q + short, FIXTURE_NAMESPACE + expected_short
        probe = out / ("check-" + short + ".lean")
        probe.write_text(f"import Lean\nimport {FIXTURE_MODULE}\nimport {module}\n"
                         f"example : {expected} := @{root}\n" + challenge(root, expected)
                         + f"\nset_option pp.universes false\n#print axioms {root}\n", encoding="utf-8")
        report = run("root-" + short, ["lake", "env", "lean", probe])
        axioms = parse_axiom_report(root, report)
        require(report.count(MARKER) == 1 and axioms is not None, f"Exact-type/axiom challenge failed: {root}")
        results.append({"root": root, "expected": expected, "exact_type_checked": True, "axioms": axioms})
    helper_results = []
    for root, module in AXIOM_ONLY:
        helper_results.append(check_axioms(root, module))

    verify_source_inputs()
    require(destination.read_bytes() == fixture_bytes, "Frozen expected bytes changed during replay")
    objects = object_hashes(before_fixture | production_cone | {FIXTURE_MODULE})
    write_json(out / "project-object-hashes.json", objects)
    write_json(out / "common-prefix-review-stock.json", {
        **identity, "status": "REVIEW_STOCK_CHECKS_PASSED", "compiler": version,
        "compiler_commit": compiler_commit, "results": results, "axiom_only_results": helper_results,
        "exact_type_checks_passed": 3, "axiom_only_checks_passed": len(helper_results),
        "fixture_before_constructor_bodies": True, "helper_first_receipt": helper_first_receipt,
        "project_source_count": len(project_sources), "project_object_file_count": len(objects),
        "log_sha256": {p.relative_to(out).as_posix(): sha256(p.read_bytes()) for p in sorted(out.rglob("*.log"))},
    })


if __name__ == "__main__":
    main()
