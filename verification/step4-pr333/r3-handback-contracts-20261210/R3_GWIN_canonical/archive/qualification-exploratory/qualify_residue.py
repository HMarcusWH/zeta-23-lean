#!/usr/bin/env python3
"""Narrow R3 GWIN orchestration using the unchanged central proof checkers.

This is not a new verification framework or an original-unit acceptance gate.
It drives the four proposed residue-class roots through existing comparator,
closure exporter, source-origin audit and controls. Cached dependency objects
remain explicitly distinct from an independent dependency rebuild.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
OWNER = HERE.parents[1]
SOURCE = OWNER / "source"
REFERENCE = Path("/workspace/scratch/76d4383f8447/pr333-r2")
VERIFY = REFERENCE / "verification/step4-pr333"
RUNTIME = Path("/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux")
STAGE = Path("/tmp/r3-gwin-proof-stage")
BULK = Path("/tmp/r3-gwin-proof-evidence")
SMALL = Path("/tmp/r3-gwin-final-small")
DEPS = Path("/tmp/r3-gwin-deps")
DECAY_PACKET = Path("/tmp/r3-gwin-decay-probes")
FIXTURE = "verification/step4-pr333/r3-gwin-20261210/ResidueClassPrimePowerExpected.lean"
FIXTURE_FREEZE = "82c516d17d5cb4c5f27787761d86d1ab9b8d7c35"
FIXTURE_SHA = "eb33b3ecffe1985381ec86f2dacfeee4eb28e49a112c4b47f57cbcc06e4cabba"
MODULE = "Zeta23.Step4Compression.Analytic.GWIN.ResidueClassPrimePower"
SUPPORT = "Zeta23.Step4Compression.Analytic.GWIN.FixedModulusDecay"
NS = "Zeta23.Step4Compression.Analytic.GWIN."
ROOTS = [(NS + n, "R3GWINExpected." + e) for n, e in (
    ("residue_psi_sub_theta_eq_sum_nonprime", "correctionIdentity"),
    ("residue_psi_sub_theta_nonneg", "correctionNonnegative"),
    ("residue_psi_sub_theta_le", "correctionBound"),
    ("residue_prime_power_absorption", "correctionAbsorption"),
)]
DECAY_REGISTRY = VERIFY / "r2-integration-20261210/SUPPLEMENTAL_ROOTS.json"
REGISTRY_DECAY_ROWS = [row for row in json.loads(DECAY_REGISTRY.read_text())["roots"]
              if row["scope"] == "gwin-decay"]
DECAY_ROWS = []  # Original fixture receipt was blocked; final scope is the four new roots only.
ALL_CLOSURE_ROOTS = [(r, MODULE) for r, _ in ROOTS] + [(r["root"], r["module"]) for r in DECAY_ROWS]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


sys.path.insert(0, str(VERIFY / "r2-integration-20261210"))
sys.path.insert(0, str(VERIFY / "integration-20261209/analytic"))
sys.path.insert(0, str(VERIFY))
import checks
import generate_probes
r2 = load("r3_reused_r2_qualify", VERIFY / "r2-integration-20261210/qualify.py")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def record(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def modpath(module):
    return Path(module.replace(".", "/") + ".lean")


def git(*args):
    return subprocess.check_output(["git", "-C", str(SOURCE), *args])


def write_source(relative, data):
    path = STAGE / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data if isinstance(data, bytes) else data.encode())


def prepare():
    require(sha(SOURCE / FIXTURE) == FIXTURE_SHA, "frozen independent fixture changed")
    require(git("show", FIXTURE_FREEZE + ":" + FIXTURE) == (SOURCE / FIXTURE).read_bytes(),
            "fixture does not match ancestor freeze")
    STAGE.mkdir(parents=True, exist_ok=True)
    require(len(REGISTRY_DECAY_ROWS) == 2, "existing gwin-decay registry root count changed")
    if not DECAY_PACKET.exists():
        registry = generate_probes.validate_registry(json.loads(DECAY_REGISTRY.read_text()), REFERENCE)
        generate_probes.generate(registry, DECAY_REGISTRY, REFERENCE, DECAY_PACKET, ["gwin-decay"])
    packet = json.loads((DECAY_PACKET / "probe-source-manifest.json").read_text())
    require(packet["root_count"] == 2 and packet["scopes"] == ["gwin-decay"],
            "existing generated scope differs")
    for relative, item in packet["files"].items():
        require(sha(DECAY_PACKET / relative) == item["sha256"], "generated gwin-decay source changed")
    if DECAY_ROWS:
        old_fixture = DECAY_ROWS[0]["fixture"]
        old_module = DECAY_ROWS[0]["fixture_module"]
        require((REFERENCE / old_fixture).read_bytes() ==
            (DECAY_PACKET / "source" / modpath(old_module)).read_bytes(), "old literal fixture changed")
        write_source(modpath(old_module), (DECAY_PACKET / "source" / modpath(old_module)).read_bytes())
        old_consumer = packet["compilation_order"]["4_exact_type_binder_axiom_consumers"][0]
        write_source(modpath(old_consumer), (DECAY_PACKET / "source" / modpath(old_consumer)).read_bytes())
    else:
        for directory in (STAGE / "R2Expected", STAGE / "R2Probe"):
            if directory.exists():
                shutil.rmtree(directory)
    write_source("ResidueClassPrimePowerExpected.lean", (SOURCE / FIXTURE).read_bytes())
    for module in (SUPPORT, MODULE):
        write_source(modpath(module), (SOURCE / modpath(module)).read_bytes())
    write_source("Step4Closure.lean", (VERIFY / "Step4Closure.lean").read_bytes())
    rows = [{"root": root, "expected": expected, "module": MODULE,
             "fixture_module": "ResidueClassPrimePowerExpected"} for root, expected in ROOTS]
    rows += DECAY_ROWS
    exact_source = generate_probes.consumer(rows, checks)
    wrappers = []
    exact_source += "\nopen Finset Real Filter\n"
    for i, row in enumerate(rows):
        fixture_path = SOURCE / FIXTURE if row["module"] == MODULE else REFERENCE / row["fixture"]
        declaration = row["expected"].rsplit(".", 1)[1]
        match = re.search(r"(?ms)^def " + re.escape(declaration) +
            r" : Prop :=\n(.*?)(?=\n(?:def |end )|\Z)", fixture_path.read_text())
        require(match is not None, "cannot independently expand literal fixture: " + declaration)
        literal = match.group(1).strip()
        wrapper = "R3Fresh.receiver_" + str(i)
        exact_source += "\ntheorem " + wrapper + " :\n  " + literal + " :=\n  @" + row["root"] + "\n"
        wrappers.append({"wrapper": wrapper, "actual_root": row["root"], "actual_module": row["module"],
            "expected": row["expected"], "literal_proposition": literal,
            "fixture_path": str(fixture_path), "fixture_sha256": sha(fixture_path)})
    write_source("R3Exact.lean", exact_source)
    (STAGE / "receiving-terms.json").write_text(json.dumps(wrappers, indent=2, sort_keys=True) + "\n")
    controls = generate_probes.control_sources(checks)
    for suffix, (text, _) in controls.items():
        write_source("Control" + suffix + ".lean", text)
    wrong = "import Lean\nimport " + MODULE + "\n" + checks.BINDER_HELPER + """
noncomputable section
open Finset Real
def R3Negative.wrongSign : Prop :=
  ∀ (q : ℕ) (a : ZMod q) (x : ℝ),
    0 ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if n.Prime ∧ (n : ZMod q) = a then Real.log n else 0) -
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0)
"""
    wrong += checks.exact_probe(ROOTS[1][0], "R3Negative.wrongSign")
    write_source("RejectWrongSign.lean", wrong)
    nonstrict = "import Lean\nimport " + SUPPORT + "\n" + checks.BINDER_HELPER + """
noncomputable section
open Filter
def R3Negative.nonStrictPower : Prop :=
  ∀ {C c beta B : ℝ}, 0 < C → 0 < c → beta ≤ 1 →
    ∀ᶠ x : ℝ in atTop,
      C * x ^ beta * (Real.log x) ^ B ≤
        x * Real.exp (-c * ((Real.log x) ^ (3 / 5 : ℝ) /
          (Real.log (Real.log x)) ^ (1 / 5 : ℝ)))
"""
    nonstrict += checks.exact_probe(NS + "fixed_power_log_absorption", "R3Negative.nonStrictPower")
    write_source("RejectNonStrictPower.lean", nonstrict)
    graph_driver = ("import Step4Closure\nimport " + MODULE +
        "\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\n"
        "run_cmd Step4Closure.exportClosure #[\n" +
        ",\n".join("  (`" + root + ", `" + module + ")" for root, module in ALL_CLOSURE_ROOTS) +
        "] " + json.dumps(str(STAGE / "closure-current.jsonl")) + "\n")
    write_source("ExportClosure.lean", graph_driver)
    return controls


def dependency_paths():
    require((DEPS / ".lake/build/lib/lean/Mathlib/NumberTheory/Chebyshev.olean").is_file(),
            "required pinned Chebyshev object not ready")
    paths = [DEPS / ".lake/build/lib/lean"]
    paths += sorted((DEPS / ".lake/packages").glob("*/.lake/build/lib/lean"))
    require(len(paths) >= 2, "package object directories are missing")
    return paths


def run_pass(args):
    tag = args.tag
    require(tag and all(c.isalnum() or c in "-_" for c in tag), "invalid pass tag")
    small, bulk = SMALL / tag, BULK / tag
    require(not small.exists() and not bulk.exists(), "evidence tag must be new")
    paths = dependency_paths()
    controls = prepare()
    small.mkdir(parents=True)
    bulk.mkdir(parents=True)
    objects = STAGE / "objects"
    deleted = []
    if objects.exists():
        for path in sorted(objects.rglob("*")):
            if path.is_file():
                deleted.append({"path": str(path), "size": path.stat().st_size, "sha256": sha(path)})
        shutil.rmtree(objects)
    objects.mkdir()
    graph = STAGE / "closure-current.jsonl"
    if graph.exists():
        graph.unlink()
    source_files = {p.relative_to(STAGE).as_posix(): {"sha256": sha(p), "size": p.stat().st_size}
                    for p in STAGE.rglob("*.lean") if objects not in p.parents}
    for relative in source_files:
        dest = small / "sources" / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(STAGE / relative, dest)
    inputs = {
        "source_head": git("rev-parse", "HEAD").decode().strip(),
        "source_tree": git("rev-parse", "HEAD^{tree}").decode().strip(),
        "source_status": git("status", "--porcelain", "--untracked-files=all").decode(),
        "fixture_freeze": FIXTURE_FREEZE, "fixture_sha256": FIXTURE_SHA,
        "r2_registry_sha256": sha(DECAY_REGISTRY), "r2_roots": DECAY_ROWS,
        "unselected_existing_r2_roots": REGISTRY_DECAY_ROWS,
        "scope": "FOUR_NEW_RESIDUE_ROOTS_ONLY",
        "r2_generated_manifest_sha256": sha(DECAY_PACKET / "probe-source-manifest.json"),
        "source_files": source_files,
        "reused_checkers": {str(p.relative_to(REFERENCE)): sha(p) for p in (
            VERIFY / "r2-integration-20261210/qualify.py",
            VERIFY / "r2-integration-20261210/generate_probes.py",
            VERIFY / "integration-20261209/analytic/checks.py", VERIFY / "Step4Closure.lean")},
        "driver_sha256": sha(Path(__file__)), "lean_path": [str(objects), *map(str, paths)],
        "dependency_objects": "CACHED_PACKAGE_OBJECTS_NOT_INDEPENDENTLY_REBUILT",
        "deleted_owned_outputs_before_pass": deleted,
        "proof_acceptance": False, "independent_supplier_admitted": False,
    }
    record(small / "inputs.json", inputs)
    shutil.copyfile(Path(__file__), small / "driver.py")
    shutil.copyfile(DECAY_PACKET / "probe-source-manifest.json", small / "r2-probe-source-manifest.json")
    shutil.copyfile(STAGE / "receiving-terms.json", small / "receiving-terms.json")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, *paths]))
    env["PATH"] = str(RUNTIME / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    commands = []

    def command(name, argv, reject=None, stdout_file=None, timeout_seconds=None):
        log = small / (name + ".log")
        start = time.monotonic()
        print("START " + name, flush=True)
        timed_out = False
        output = stdout_file.open("xb") if stdout_file else None
        with log.open("xb") as stream:
            proc = subprocess.Popen([str(x) for x in argv], cwd=STAGE, env=env,
                stdout=output or stream, stderr=stream if output else subprocess.STDOUT)
            while True:
                try:
                    proc.wait(timeout=30)
                    break
                except subprocess.TimeoutExpired:
                    sample = {"seconds": time.monotonic() - start, "pid": proc.pid}
                    status = Path("/proc") / str(proc.pid) / "status"
                    if status.exists():
                        sample["memory"] = [line for line in status.read_text().splitlines()
                            if line.startswith(("VmRSS:", "VmSize:", "Threads:"))]
                    with (small / (name + ".process.jsonl")).open("a") as process_log:
                        process_log.write(json.dumps(sample, sort_keys=True) + "\n")
                    print("RUNNING " + name + " " + str(round(sample["seconds"])) + "s", flush=True)
                    if timeout_seconds is not None and sample["seconds"] >= timeout_seconds:
                        timed_out = True
                        proc.kill()
                        proc.wait()
                        break
        if output:
            output.close()
        row = {"name": name, "argv": list(map(str, argv)), "cwd": str(STAGE),
            "exit_code": proc.returncode, "seconds": time.monotonic() - start,
            "log": log.name, "sha256": sha(log), "rejection_marker": reject,
            "timed_out": timed_out, "timeout_seconds": timeout_seconds}
        if stdout_file:
            row["stdout_file"] = str(stdout_file)
            row["stdout_sha256"] = sha(stdout_file)
            row["stdout_bytes"] = stdout_file.stat().st_size
        record(small / (name + ".command.json"), row)
        commands.append(row)
        text = log.read_text(errors="replace")
        r2.check_command_result(proc.returncode, text, reject)
        print("PASS " + name, flush=True)
        return text

    def compile(module, reject=None, export=False):
        relative = modpath(module)
        target = objects / relative.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        argv = [RUNTIME / "bin/lean", "-j1"]
        if export:
            argv += ["--tstack=400000"]
        argv += ["--root=" + str(STAGE), "-o", target, "-i", target.with_suffix(".ilean"), relative]
        result = command("compile-" + module, argv, reject, timeout_seconds=360)
        if reject is None:
            require(target.is_file(), "successful compilation emitted no object")
        return result

    state = {"status": "RUNNING", "roots": [r for r, _ in ALL_CLOSURE_ROOTS],
        "new_roots": [r for r, _ in ROOTS], "existing_r2_roots": [r["root"] for r in DECAY_ROWS],
        "stock": "NOT_RUN", "closure": "NOT_RUN", "fresh_stock_kernel": "NOT_RUN",
        "repeat": "NOT_RUN", "alternate": "NOT_RUN", "independent_dependency_rebuild": "NOT_RUN",
        "proof_acceptance": False, "independent_supplier_admitted": False}
    try:
        require(sha(RUNTIME / "bin/lean") == r2.COMPILER_SHA256, "compiler executable hash differs")
        version = command("compiler-version", [RUNTIME / "bin/lean", "--version"])
        require("4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version,
                "compiler epoch differs")
        if args.runtime_receipt:
            receipt = Path(args.runtime_receipt)
            runtime_record = json.loads(receipt.read_text())
            if runtime_record.get("schema") == "R2_GWIN_AUTHENTICATED_ARCHIVE_MANIFEST_RECHECK_V1":
                require(runtime_record.get("status") == "PASS" and runtime_record.get("errors") == []
                    and runtime_record.get("checked_members") == 12770
                    and runtime_record.get("source_comparison_status") == "PASS"
                    and runtime_record.get("source_comparison_not_reclassified") is True
                    and runtime_record.get("source_archive_sha256") == r2.ARCHIVE_SHA256
                    and Path(runtime_record["installed_root"]).resolve() == RUNTIME.resolve(),
                    "parent runtime manifest recheck is incomplete")
                members = receipt.with_name("members.json")
                require(sha(members) == runtime_record["members_sha256"], "parent member receipt changed")
                require(len(json.loads(members.read_text())) == 12770, "runtime member count differs")
                state["runtime_authentication"] = {
                    "status": "PARENT_AUTHENTICATED_ARCHIVE_MANIFEST_RECHECK_PASS",
                    "receipt_sha256": sha(receipt), "members_sha256": sha(members),
                    "member_count": 12770, "canonical_r2_runtime_receipt": False}
            else:
                state["runtime_authentication"] = r2.validate_runtime(receipt,
                    {"path": str(RUNTIME / "bin/lean"), "sha256": r2.COMPILER_SHA256})
            state["runtime_receipt"] = str(receipt)
        else:
            state["runtime_authentication"] = "EXTERNAL_PARENT_RECEIPT_REQUIRED"
        compile("ResidueClassPrimePowerExpected")
        if DECAY_ROWS:
            compile(DECAY_ROWS[0]["fixture_module"])
        compile(SUPPORT)
        compile(MODULE)
        for suffix, (_, diagnostic) in controls.items():
            text = compile("Control" + suffix, diagnostic)
            if diagnostic is None:
                checks.check_stock_log(text, ["R2ProbeControl.actual"])
        compile("RejectWrongSign", checks.TYPE_FAILURE)
        compile("RejectNonStrictPower", checks.TYPE_FAILURE)
        state["axioms"] = checks.check_stock_log(compile("R3Exact"), [r for r, _ in ALL_CLOSURE_ROOTS])
        if DECAY_ROWS:
            packet = json.loads((DECAY_PACKET / "probe-source-manifest.json").read_text())
            old_consumer = packet["compilation_order"]["4_exact_type_binder_axiom_consumers"][0]
            state["axioms"].update(checks.check_stock_log(compile(old_consumer),
                [row["root"] for row in DECAY_ROWS]))
        state["stock"] = "STOCK_EXACT_PASS"
        compile("Step4Closure")
        compile("ExportClosure", export=True)
        required = ["Chebyshev.psi_sub_theta_le", "Chebyshev.psi_sub_theta_eq_sum_not_prime",
                    NS + "fixed_power_log_absorption", "ArithmeticFunction.vonMangoldt_apply_prime"]
        state["closure_audit"] = r2.audit_graph(graph, ALL_CLOSURE_ROOTS,
            [SUPPORT, MODULE], "gwin-residue-class", {"required_actual_inputs": required})
        state["closure"] = "CLOSURE_PASS"
        raw_graph = bulk / "closure.jsonl"
        shutil.copyfile(graph, raw_graph)
        with graph.open("rb") as src, (small / "closure.jsonl.gz").open("xb") as raw:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as dst:
                shutil.copyfileobj(src, dst)
        record(small / "closure-audit.json", state["closure_audit"])
        retained = {}
        for path in sorted(objects.rglob("*")):
            if path.is_file():
                relative = path.relative_to(objects)
                dest = bulk / "objects" / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, dest)
                retained[relative.as_posix()] = {"size": path.stat().st_size, "sha256": sha(path)}
        state["retained_objects"] = retained
        state["object_bytes"] = sum(v["size"] for v in retained.values())
        if state["object_bytes"] < 10 * 1024 * 1024:
            shutil.copytree(bulk / "objects", small / "objects")
            state["physical_object_copy"] = True
        else:
            state["physical_object_copy"] = False
        require(all(sha(STAGE / p) == row["sha256"] for p, row in source_files.items()),
                "source changed during proof pass")
        require(sha(RUNTIME / "bin/lean") == r2.COMPILER_SHA256, "compiler changed during pass")
        state["status"] = "STOCK_EXACT_CLOSURE_PASS"
        if not args.skip_fresh:
            wrappers = json.loads((small / "receiving-terms.json").read_text())
            export = bulk / "receiving-terms.export.jsonl"
            runtime_sources = [RUNTIME / "src/lean/LeanChecker.lean",
                RUNTIME / "src/lean/LeanExport.lean", RUNTIME / "src/lean/LeanExport/Basic.lean"]
            state["fresh_stock_bindings"] = {
                "compiler": {"path": str(RUNTIME / "bin/lean"), "sha256": sha(RUNTIME / "bin/lean")},
                "binaries": {name: sha(RUNTIME / "bin" / name) for name in ("leanexport", "leanchecker")},
                "runtime_sources": {str(p): sha(p) for p in runtime_sources},
                "mode": "NAMED_LITERAL_RECEIVING_TERMS_EXPORT_REPLAY_IN_EMPTY_STOCK_ENVIRONMENT",
                "canonical_full_import_fresh_pass": False,
                "alternate_checker": False,
            }
            for path in runtime_sources:
                shutil.copyfile(path, small / ("runtime-" + path.name))
            try:
                command("stock-export", [RUNTIME / "bin/leanexport", "R3Exact", "--",
                    *[row["wrapper"] for row in wrappers]], stdout_file=export, timeout_seconds=240)
                state["stock_export"] = {"sha256": sha(export), "bytes": export.stat().st_size,
                    "roots": [row["wrapper"] for row in wrappers]}
                with export.open("rb") as src, (small / "receiving-terms.export.jsonl.gz").open("xb") as raw:
                    with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as dst:
                        shutil.copyfileobj(src, dst)
                text = command("fresh-stock-kernel-export", [RUNTIME / "bin/leanchecker", "--from-export", export],
                    timeout_seconds=240)
                require("Lean default kernel accepts the solution" in text,
                    "missing fresh stock export acceptance marker")
                state["fresh_stock_kernel"] = "NARROW_EXPORT_FRESH_STOCK_PASS"
                state["status"] = "STOCK_EXACT_CLOSURE_NARROW_FRESH_KERNEL_PASS"
            except Exception as error:
                state["fresh_stock_kernel"] = "FAILED_OR_BLOCKED_NARROW_EXPORT"
                state["fresh_stock_error"] = str(error)
                state["status"] = "STOCK_EXACT_CLOSURE_PASS_FRESH_BLOCKED"
        else:
            state["fresh_stock_kernel"] = "NOT_REPEATED_EXPLICITLY"
    except Exception as error:
        state["status"] = "FAILED_OR_BLOCKED"
        state["error"] = str(error)
        raise
    finally:
        state["commands"] = commands
        state["inputs_sha256"] = sha(small / "inputs.json")
        record(small / "result.json", state)


def compare(first, second):
    left, right = SMALL / first, SMALL / second
    a, b = [json.loads((p / "result.json").read_text()) for p in (left, right)]
    require(all(v["stock"] == "STOCK_EXACT_PASS" and v["closure"] == "CLOSURE_PASS"
        and "retained_objects" in v for v in (a, b)), "both passes must complete stock and closure")
    ia, ib = [json.loads((p / "inputs.json").read_text()) for p in (left, right)]
    for key in ("source_files", "reused_checkers", "driver_sha256", "lean_path"):
        require(ia[key] == ib[key], "repeat input differs: " + key)
    require(a["retained_objects"] == b["retained_objects"], "repeat object inventories or hashes differ")
    comparisons = []
    for relative, row in a["retained_objects"].items():
        p = BULK / first / "objects" / relative
        q = BULK / second / "objects" / relative
        require(sha(p) == sha(q) == row["sha256"] and p.read_bytes() == q.read_bytes(),
                "repeat retained raw object differs: " + relative)
        comparisons.append({"path": relative, **row, "raw_equal": True})
    ga, gb = BULK / first / "closure.jsonl", BULK / second / "closure.jsonl"
    require(ga.read_bytes() == gb.read_bytes() and a["closure_audit"] == b["closure_audit"],
            "repeat raw graph or audits differ")
    require(a["axioms"] == b["axioms"], "repeat axiom reports differ")
    export_equal = None
    if "stock_export" in a and "stock_export" in b:
        ea, eb = BULK / first / "receiving-terms.export.jsonl", BULK / second / "receiving-terms.export.jsonl"
        export_equal = ea.read_bytes() == eb.read_bytes()
        require(export_equal and a["stock_export"] == b["stock_export"], "repeat raw stock export differs")
    result = {"status": "REPEAT_PASS", "first": first, "second": second,
        "same_logical_paths": True, "source_files": ia["source_files"], "object_comparisons": comparisons,
        "graph_raw_equal": True, "closure": a["closure_audit"], "axioms": a["axioms"],
        "stock_export_raw_equal": export_equal,
        "fresh_stock_kernel": {first: a["fresh_stock_kernel"], second: b["fresh_stock_kernel"]},
        "dependency_cache_reused": True, "independent_dependency_rebuild": "NOT_RUN",
        "alternate": "NOT_RUN", "proof_acceptance": False, "independent_supplier_admitted": False}
    record(SMALL / (first + "-" + second + "-repeat.json"), result)
    print(json.dumps({"status": result["status"], "objects": len(comparisons),
                      "declarations": a["closure_audit"]["declarations"]}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("prepare")
    p = sub.add_parser("pass")
    p.add_argument("tag")
    p.add_argument("--runtime-receipt")
    p.add_argument("--skip-fresh", action="store_true", help="record narrow export fresh kernel NOT_REPEATED")
    p = sub.add_parser("compare")
    p.add_argument("first")
    p.add_argument("second")
    args = parser.parse_args()
    if args.action == "prepare":
        prepare()
        print("Generated source only; no Lean process started.")
    elif args.action == "pass":
        run_pass(args)
    else:
        compare(args.first, args.second)
