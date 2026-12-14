#!/usr/bin/env python3
"""Check only the Init-based M55 clearing arithmetic, never the S4Q supplier.

Two fresh source builds, independently frozen exact types, allowed axioms and
the unchanged four-channel declaration exporter are recorded separately from
any full arithmetic-context, alternate-kernel or scientific-admission gate.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

FREEZE = "13be9218945a27c878ad46d288a9e788db0885f7"
FIXTURE_BLOB = "4b8c3cade4b388e44e5fea71bd96d1d994ddc963"
BASE = "35de178dbbca5700ec884f368ec7849075a296fe"
COMPILER = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MODULE = "Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ClearingArithmetic"
SOURCE = MODULE.replace(".", "/") + ".lean"
FIXTURE = "verification/step4-pr333/expected/M55ClearingArithmeticExpected.lean"
EXPECTED_MODULE = "Step4PR333Expected.M55ClearingArithmeticExpected"
EXPECTED_SOURCE = EXPECTED_MODULE.replace(".", "/") + ".lean"
NAMESPACE = "Zeta23Arithmetic.Research.Step4Compression.Continuation."
EXPECTED_NAMESPACE = "Step4PR333Expected.M55ClearingArithmetic."
ROOTS = [(NAMESPACE + "m55_clearing_product_ne_zero", "Nonzero"),
         (NAMESPACE + "m55_step_product_dvd", "Divides")]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", required=True, type=Path)
    ap.add_argument("--head", required=True)
    ap.add_argument("--prefix", required=True, type=Path)
    ap.add_argument("--compact-lakefile", required=True, type=Path)
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    repo, prefix, out = args.repo.resolve(), args.prefix.resolve(), args.out.resolve()
    require(not out.exists(), "Use a fresh output directory")
    require(not os.environ.get("LEAN_PATH"), "No inherited project search path is permitted")
    out.mkdir(parents=True)

    def git(*parts):
        return subprocess.check_output(["git", "-C", str(repo), *parts])

    head = git("rev-parse", args.head + "^{commit}").decode().strip()
    git("merge-base", "--is-ancestor", FREEZE, head)
    require(not git("ls-tree", FREEZE, "--", SOURCE), "Proof source preceded the fixture freeze")
    require(git("rev-parse", FREEZE + ":" + FIXTURE).decode().strip() == FIXTURE_BLOB,
            "Wrong independent fixture freeze")
    require(git("rev-parse", head + ":" + FIXTURE).decode().strip() == FIXTURE_BLOB,
            "Candidate changed the frozen expected fixture")
    source = git("show", head + ":" + SOURCE)
    fixture = git("show", head + ":" + FIXTURE)
    for label, content in (("candidate", source), ("fixture", fixture)):
        require(re.findall(rb"^import\s+([^\n]+)", content, re.M) == [b"Init"],
                label + " must import only Init")

    policy = repo / "verification/step4-pr333"
    policy_hashes = {}
    for name in ("intake_successor.py", "intake_gate.py", "m36_policy.py", "replay_successor.py",
                 "closure_successor.py", "Step4Closure.lean"):
        path = "verification/step4-pr333/" + name
        content = (repo / path).read_bytes()
        require(content == git("show", head + ":" + path) == git("show", BASE + ":" + path),
                "Original policy helper changed: " + path)
        policy_hashes[path] = sha(content)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(policy))
    from intake_successor import challenge, MARKER
    from m36_policy import parse_axiom_report
    from replay_successor import direct_elaboration_args, direct_elaboration_profile
    from closure_successor import outputs
    for mod in tuple(sys.modules.values()):
        filename = getattr(mod, "__file__", None)
        if filename and Path(filename).resolve().parent == policy:
            path = Path(filename).resolve().relative_to(repo).as_posix()
            content = (repo / path).read_bytes()
            require(content == git("show", head + ":" + path), "Loaded helper differs from candidate")
            policy_hashes[path] = sha(content)
    profile = direct_elaboration_profile("compact", args.compact_lakefile.read_bytes())
    lean = prefix / "bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    githash = subprocess.check_output([lean, "--githash"], text=True).strip()
    require(re.search(r"\bversion 4\.35\.0,", version) and githash == COMPILER,
            "Wrong stock compiler epoch")
    identity = {
        "scope": "M55 finite clearing arithmetic only", "commit": head,
        "tree": git("rev-parse", head + "^{tree}").decode().strip(),
        "fixture_freeze": FREEZE, "fixture_blob": FIXTURE_BLOB,
        "source_blob": git("rev-parse", head + ":" + SOURCE).decode().strip(),
        "source_sha256": sha(source), "fixture_sha256": sha(fixture),
        "compiler": version, "compiler_commit": githash,
        "lean_binary_sha256": sha(lean.read_bytes()),
        "init_object_sha256": sha((prefix / "lib/lean/Init.olean").read_bytes()),
        "mathlib_imported": False, "profile": profile, "original_helper_sha256": policy_hashes,
        "runner_sha256": sha(Path(__file__).read_bytes()),
        "supplier_qualification": False, "full_m55_context_qualified": False,
        "original_eleven_units_promoted": 0, "alternate_kernel": "PENDING",
        "canonical_admission": False, "scientific_admission": False,
    }
    save(out / "preflight.json", identity)
    builds = []
    for pass_name in ("first", "repeat"):
        work = out / pass_name
        work.mkdir()
        objects = work / "objects"
        objects.mkdir()
        require(not list(objects.rglob("*.olean")), "Project objects must start empty")
        env = dict(os.environ, LEAN_PATH=str(objects), LEAN_NUM_THREADS="1")
        logs = work / "logs"
        logs.mkdir()

        def run(label, path, output=None, expected_failure=False):
            command = [str(lean), *direct_elaboration_args(path.relative_to(work).as_posix(), profile),
                       "--root=" + str(work)]
            if output:
                output.parent.mkdir(parents=True, exist_ok=True)
                command += ["-o", str(output)]
            command.append(str(path))
            print("START", pass_name, label, flush=True)
            start = time.monotonic()
            log = logs / (label + ".log")
            with log.open("wb") as handle:
                result = subprocess.run(command, cwd=work, env=env, stdout=handle, stderr=subprocess.STDOUT)
            report = log.read_text(errors="replace")
            require((result.returncode != 0) if expected_failure else (result.returncode == 0),
                    label + " unexpected exit " + str(result.returncode) + "\n" + report[-10000:])
            print("PASS", pass_name, label, round(time.monotonic() - start, 3), flush=True)
            return report

        # A fresh expected object is built before any candidate object in each pass.
        expected_path = work / EXPECTED_SOURCE
        expected_path.parent.mkdir(parents=True)
        expected_path.write_bytes(fixture)
        run("frozen-expected", expected_path, objects / Path(EXPECTED_SOURCE).with_suffix(".olean"))
        source_path = work / SOURCE
        source_path.parent.mkdir(parents=True)
        source_path.write_bytes(source)
        run("candidate", source_path, objects / Path(SOURCE).with_suffix(".olean"))
        checked = []
        for root, short in ROOTS:
            target = EXPECTED_NAMESPACE + short
            probe = work / ("Check" + short + ".lean")
            probe.write_text("import Lean\nimport " + EXPECTED_MODULE + "\nimport " + MODULE + "\n"
                             + f"example : {target} := @{root}\n" + challenge(root, target)
                             + f"\nset_option pp.universes false\n#print axioms {root}\n")
            report = run("exact-type-axioms-" + short, probe)
            axioms = parse_axiom_report(root, report)
            require(report.count(MARKER) == 1 and axioms is not None, "Exact type/axiom failure")
            checked.append({"root": root, "expected": target, "axioms": axioms,
                            "rigid_exact_type_passed": True})
        negative = work / "RejectWrongType.lean"
        negative.write_text("import Lean\nimport " + MODULE
                            + "\ndef M55ClearingNegative.WrongTarget : Prop := False\n"
                            + challenge(ROOTS[0][0], "M55ClearingNegative.WrongTarget"))
        report = run("negative-exact-type", negative, expected_failure=True)
        require(MARKER not in report, "Wrong exact type was accepted")
        require(parse_axiom_report(ROOTS[0][0], "'" + ROOTS[0][0]
                                  + "' depends on axioms: [sorryAx]\n") is None,
                "Forbidden-axiom parser negative control failed")

        extractor = work / "Step4Closure.lean"
        extractor.write_bytes((policy / "Step4Closure.lean").read_bytes())
        run("closure-extractor", extractor, objects / "Step4Closure.olean")
        graph = work / "dependency-closure.jsonl"
        roots = [(root, MODULE) for root, _ in ROOTS]
        driver = work / "ClosureAudit.lean"
        driver.write_text("import Step4Closure\nimport " + MODULE + "\n"
                          + "set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n"
                          + "  Step4Closure.exportClosure #[\n"
                          + ",\n".join(f"    (`{root}, `{origin})" for root, origin in roots)
                          + "\n  ] " + json.dumps(str(graph)) + "\n")
        run("four-channel-closure", driver)
        closure = outputs(graph, roots)
        rows = [json.loads(line) for line in graph.read_text().splitlines()]
        origins = sorted({row["module"] for row in rows if "module" in row})
        require(all(origin == MODULE or origin == "Init" or origin.startswith("Init.") for origin in origins),
                "Arithmetic root closure contains a non-Init external origin")
        require(closure["project_declarations"] == sorted(root for root, _ in ROOTS),
                "Unexpected project declarations in the arithmetic root closure")
        require(source_path.read_bytes() == source and expected_path.read_bytes() == fixture,
                "Sources changed during replay")
        build = {
            "pass": pass_name, "preexisting_project_objects": 0,
            "fixture_before_candidate": True, "roots": checked, "closure": closure,
            "closure_origins": origins, "negative_exact_type_rejected": True,
            "forbidden_axiom_parser_control_rejected": True,
            "objects": {str(p.relative_to(objects)): sha(p.read_bytes())
                        for p in objects.rglob("*") if p.is_file()},
            "logs": {str(p.relative_to(work)): sha(p.read_bytes()) for p in logs.glob("*.log")},
        }
        save(work / "receipt.json", build)
        builds.append(build)
    require(builds[0]["roots"] == builds[1]["roots"], "Fresh repeats disagree on exact types or axioms")
    require(builds[0]["closure"]["closure_sha256"] == builds[1]["closure"]["closure_sha256"],
            "Fresh repeats disagree on their exported closure")
    save(out / "m55-clearing-arithmetic-stock.json", {
        **identity, "status": "TWO_FRESH_STOCK_TYPE_AXIOM_CLOSURE_PASSES",
        "fresh_builds": 2, "exact_type_checks": 4, "closure_audits": 2,
        "root_count": 2, "builds": builds,
        "proof_scope": "Two general natural-number clearing lemmas, not the actual Data wrapper",
    })
    print("M55_CLEARING_ARITHMETIC_STOCK_PASS", flush=True)


if __name__ == "__main__":
    main()
