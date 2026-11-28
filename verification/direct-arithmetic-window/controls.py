#!/usr/bin/env python3
"""Source controls, real Lean audit fixtures, and independent-checker controls."""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


stage = load("stage")
evidence = load("evidence")
routes = stage.routes


def tamper_export(source, target, theorem):
    names, count = {0: ""}, 0
    with source.open() as src, target.open("w") as dst:
        for line in src:
            obj = json.loads(line)
            if "str" in obj:
                x = obj["str"]
                names[obj["in"]] = ".".join(x for x in (names[x["pre"]], x["str"]) if x)
            elif "num" in obj:
                x = obj["num"]
                names[obj["in"]] = names[x["pre"]] + "." + str(x["i"])
            if "thm" in obj and names.get(obj["thm"]["name"]) == theorem:
                # Valid NDJSON, unchanged statement, deliberately ill-typed proof:
                # the proposition itself has type Prop, not a proof of itself.
                obj["thm"]["value"] = obj["thm"]["type"]
                count += 1
            dst.write(json.dumps(obj, separators=(",", ":")) + "\n")
    stage.require(count == 1, "tamper control did not find exactly one target theorem")


def validate_tampered_rejection(text, exit_code):
    stage.require(exit_code != 0, "tampered proof unexpectedly accepted")
    # Official Nanoda reports this assertion for the observed type mismatch.
    # A generic panic or a missing declaration is not the intended rejection.
    pattern = r"mismatch|expected|typecheck|type check|assertion failed: self\.def_eq\(u, v\)"
    stage.require(re.search(pattern, text, re.I), "tampered proof failed for an unrelated reason")
    for kernel in ("Lean default", "Lean paranoid", "nanoda"):
        stage.require(kernel + " kernel rejected the solution" in text, "tampered proof not rejected by " + kernel)


class SourceControls(unittest.TestCase):
    def test_legacy_profile_keeps_original_route(self):
        selected = routes.profile()
        lock = stage.read_json(HERE / "SOURCE_LOCK.json")
        self.assertEqual(selected["roots"], stage.ROOTS)
        self.assertEqual(selected["terminal"], lock["terminal"])
        self.assertEqual(selected["comparison_name"], lock["comparison_name"])
        self.assertEqual(routes.identity(selected), {})
        self.assertEqual(selected["audit_sources"]["terminal"],
                         [("verification/direct-arithmetic-window/" + name + ".lean",
                           "DirectWindowAudit/" + target + ".lean") for name, target in stage.AUDITS.items()])
        self.assertEqual(selected["expected_paths"]["native-frontier"], [])
        with self.assertRaisesRegex(ValueError, "unknown verification route"):
            routes.profile("../arbitrary-profile")

    def test_route_identity_cannot_be_missing_or_mixed(self):
        selected = routes.profile("displacement")
        identity = routes.identity(selected)
        routes.validate_identity(identity, selected)
        for key in identity:
            wrong = dict(identity); wrong.pop(key)
            with self.subTest(missing=key), self.assertRaisesRegex(ValueError, "route identity mismatch"):
                routes.validate_identity(wrong, selected)
            wrong = dict(identity); wrong[key] = "spectral-or-stale"
            with self.subTest(changed=key), self.assertRaisesRegex(ValueError, "route identity mismatch"):
                routes.validate_identity(wrong, selected)
        with self.assertRaisesRegex(ValueError, "route identity mismatch"):
            routes.validate_identity(identity, routes.profile())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def legacy_receipt(path, phase, route=routes.DEFAULT):
                return {"phase": phase, "head": "same", "tree": "same", "run_id": "1", "run_attempt": "1"}
            with patch.object(evidence, "verify", side_effect=legacy_receipt), self.assertRaisesRegex(ValueError, "route identity mismatch"):
                evidence.aggregate(root, root / "acceptance.json", "displacement")

    def test_source_policy_follows_candidate_epoch_not_proof_route(self):
        runner = load("run")
        source = {"head": "child-head", "tree": "child-tree"}
        child = {"schema": "RHRC_DIRECT_DISPLACEMENT_SOURCE_INSPECTION_V1", "status": "PASS_SOURCE_SCOPE_ONLY",
                 "checked_commit": source["head"], "checked_tree": source["tree"]}
        legacy, direct = routes.profile(), routes.profile("displacement")
        routes.validate_source_policy(child, source, legacy)
        routes.validate_source_policy(child, source, direct)
        parent = dict(child, schema="RHRC_DIRECT_WINDOW_SOURCE_INSPECTION_V1")
        routes.validate_source_policy(parent, source, legacy)
        with self.assertRaisesRegex(ValueError, "wrong candidate source policy"):
            routes.validate_source_policy(parent, source, direct)
        with self.assertRaisesRegex(ValueError, "different head/tree"):
            routes.validate_source_policy(dict(child, checked_commit="parent-head"), source, legacy)
        argv = runner.source_policy_command(Path("/source"), Path("/evidence/policy.json"))
        self.assertEqual(argv[2:5], ["-m", "research.RHRC.integration.opica_composition.cli", "check-descendant"])
        self.assertNotIn("direct_displacement_scope", " ".join(map(str, argv)))
        self.assertEqual(legacy["terminal"], "Zeta23.RHReference.riemannHypothesis_direct_arithmetic_windows")

    def test_displacement_comparator_target_and_policy_are_fixed(self):
        selected = routes.profile("displacement")
        valid = routes.comparator_config(selected)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "config.json"
            selected = dict(selected, config_path=path)
            for key, value, diagnostic in (("theorem_names", ["direct_window_rh"], "comparator target"),
                                           ("permitted_axioms", ["propext", "Classical.choice", "Quot.sound", "sorryAx"], "axiom/kernel policy"),
                                           ("external_kernels", {}, "axiom/kernel policy")):
                wrong = dict(valid); wrong[key] = value
                path.write_text(json.dumps(wrong))
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, diagnostic):
                    routes.comparator_config(selected)

    def test_forbidden_route_dependency_is_checked_in_full_edges(self):
        root_name, inner, banned = "Fixture.root", "Fixture.inner", "Fixture.forbidden"
        spec = {"name": root_name, "phase": "native-frontier", "role": "native", "exact_type": None,
                "required": [inner], "direct": [inner], "forbidden": [banned]}
        manifest = {"schema": "DIRECT_DISPLACEMENT_ROOTS_V1", "roots": [spec]}
        selected = routes.profile("displacement")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); audit = root / "audit"; audit.mkdir()
            row = {"schema": "DIRECT_WINDOW_AUDIT_V1", "root": root_name, "role": "native",
                   "complete_structural_edges": True, "axioms": [], "required": [inner], "direct": [inner],
                   "forbidden": [banned], "type": "True", "type_expr": "fixture", "count": 2}
            row_path = audit / (root_name + ".json")
            edge_path = audit / (root_name + ".edges.jsonl")
            def edge(name, refs):
                return {"name": name, "module": "Fixture", "type_refs": [], "value_refs": refs, "structural_refs": []}
            edges = [edge(root_name, [inner]), edge(inner, [])]
            def save():
                row_path.write_text(json.dumps(row))
                edge_path.write_text("".join(json.dumps(e) + "\n" for e in edges))
            real_read = evidence.read
            def read(path):
                return manifest if path == selected["roots_path"] else real_read(path)
            save()
            with patch.object(evidence, "read", side_effect=read):
                self.assertEqual(set(evidence.validate_audits(root, "native-frontier", "displacement")), {root_name})
                edges[1]["value_refs"] = [banned]; edges.append(edge(banned, [])); row["count"] = 3; save()
                with self.assertRaisesRegex(ValueError, "forbidden route dependency"):
                    evidence.validate_audits(root, "native-frontier", "displacement")
                edges.pop(); edges[1]["value_refs"] = []; row["count"] = 2
                edges[0]["value_refs"] = []; save()
                with self.assertRaisesRegex(ValueError, "missing required direct proof edge"):
                    evidence.validate_audits(root, "native-frontier", "displacement")

    def test_imports_ignore_nested_comments(self):
        src = b'import A\n/- import Never\n/- import Nested -/\nimport this file.\n-/\nimport B C -- tail\n'
        self.assertEqual(stage.imports(src), ["A", "B", "C"])
        self.assertEqual(stage.imports(b'import A\ndef s := "text\nimport NotAnImport\n"\n'), ["A"])

    def test_bad_paths(self):
        for path in ("../x", "/x", "a//b", "a\\b", "a/./b"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                stage.safe(path)

    def test_project_cache_symlinks_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); project = root / "stage"; project.mkdir()
            external = root / "external"; external.mkdir()
            (external / "stale.olean").write_bytes(b"inherited object")
            cache = project / ".lake"
            cache.symlink_to(external, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "symlink project cache"):
                stage.project_cache_is_fresh(project)
            cache.unlink(); cache.mkdir()
            (cache / "build").symlink_to(external, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "symlink project cache"):
                stage.project_cache_is_fresh(project)
            (cache / "build").unlink()
            packages = cache / "packages"; packages.mkdir()
            (packages / "cached.olean").write_bytes(b"dependency object")
            self.assertTrue(stage.project_cache_is_fresh(project))
            (cache / "lakefile.olean").write_bytes(b"stale project configuration")
            self.assertFalse(stage.project_cache_is_fresh(project))

    def test_dependency_preparation_rejects_source_mutation(self):
        runner = load("run")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); package = root / ".lake/packages/mathlib"
            package.mkdir(parents=True)
            (package / ".gitignore").write_text(".lake/\n*.hash\n")
            (package / "Source.lean").write_text("-- pinned source\n")
            def git(*args):
                return subprocess.check_output(["git", "-C", str(package), *args], stderr=subprocess.STDOUT)
            git("init", "--quiet"); git("add", ".")
            git("-c", "user.name=Control", "-c", "user.email=control@example.invalid", "commit", "--quiet", "-m", "fixture")
            pin = git("rev-parse", "HEAD").decode().strip()
            (root / "lake-manifest.json").write_text(json.dumps({"packages": [{"type": "git", "name": "mathlib", "rev": pin}]}))
            class FixtureRun:
                args = argparse.Namespace(jobs=2)
                out = root / "preparation"
                mutate = False
                def command(self, argv, _name, cwd, _env):
                    if argv[1:] != ["build", "Mathlib"] or cwd != root:
                        raise ValueError("preparation attempted a different target")
                    cache = package / ".lake"; cache.mkdir(exist_ok=True)
                    (cache / "cached.olean.hash").write_text("metadata")
                    if self.mutate:
                        (package / "Untracked.lean").write_text("-- unexpected source\n")
            fixture = FixtureRun()
            with patch.dict(runner.LOCK, mathlib=pin):
                runner.prepare_dependencies(fixture, root, root / "compiler")
                self.assertTrue((fixture.out / "dependency-packages-after.json").is_file())
                fixture.mutate = True
                with self.assertRaisesRegex(ValueError, "package source changed"):
                    runner.prepare_dependencies(fixture, root, root / "compiler")

    def test_exact_comparator_export_roots(self):
        config = json.loads((HERE / "comparator/config.json").read_text())
        config["theorem_names"] = ["direct_window_preflight"]
        primitives = ["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
                      "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
                      "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
                      "optParam", "autoParam", "semiOutParam", "outParam"]
        expected = ["lake", "env", "exporter", "PreflightSolution", "--", "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
                    "direct_window_preflight", "propext", "Quot.sound", "Classical.choice", *primitives]
        self.assertEqual(stage.comparator_export_command("lake", "exporter", "PreflightSolution", config), expected)
        lock = stage.read_json(HERE / "SOURCE_LOCK.json")
        lock["comparator_export_roots"]["primitive_targets"].append("outParam")
        with patch.object(stage, "read_json", return_value=lock), self.assertRaisesRegex(ValueError, "duplicate"):
            stage.comparator_export_command("lake", "exporter", "PreflightSolution", config)
        config["permitted_axioms"].append("Lean.trustCompiler")
        with self.assertRaisesRegex(ValueError, "axiom policy"):
            stage.comparator_export_command("lake", "exporter", "PreflightSolution", config)

    def test_observed_nanoda_type_rejection(self):
        observed = """Running Lean paranoid kernel on solution
Lean paranoid kernel rejected the solution
Running nanoda kernel on solution
thread 'thread_2' (5) panicked at src/tc.rs:955:71:
assertion failed: self.def_eq(u, v)
thread 'main' (2) panicked at src/tc.rs:173:26:
A thread in `check_all_declars` panicked while being joined: Any { .. }
nanoda kernel rejected the solution
Running Lean default kernel on solution
error: Lean paranoid exited with 1
Lean default kernel rejected the solution
"""
        validate_tampered_rejection(observed, 1)
        unrelated = observed.replace("assertion failed: self.def_eq(u, v)",
                                     "declaration not found in infer_const, Lean.trustCompiler")
        with self.assertRaisesRegex(ValueError, "unrelated reason"):
            validate_tampered_rejection(unrelated, 101)
        with self.assertRaisesRegex(ValueError, "not rejected by nanoda"):
            validate_tampered_rejection(observed.replace("nanoda kernel rejected the solution", ""), 1)
        with self.assertRaisesRegex(ValueError, "unexpectedly accepted"):
            validate_tampered_rejection(observed, 0)

    def test_changed_effective_source_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp); (p / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n")
            (p / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "pin"}]}))
            (p / "Proof.lean").write_text("theorem good : True := True.intro\n")
            receipt = p.parent / (p.name + ".json")
            data = {"schema": "DIRECT_WINDOW_STAGE_V1", "head": "head", "source_toolchain": "leanprover/lean4:v4.33.1",
                    "mathlib": "pin", "files": [{"path": n, "sha256": h} for n,h in stage.staged_files(p).items()]}
            receipt.write_text(json.dumps(data))
            try:
                stage.verify_stage(p, receipt)
                (p / "Proof.lean").write_text("axiom bad : False\n")
                with self.assertRaises(ValueError): stage.verify_stage(p, receipt)
            finally:
                receipt.unlink()

    def test_mixed_candidate_and_missing_phase_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def fake(path, phase, route=routes.DEFAULT):
                return {"phase": phase, "head": "bad" if phase == "alternate-checker" else "good",
                        "tree": "t", "run_id": "1", "run_attempt": "1"}
            with patch.object(evidence, "verify", side_effect=fake), self.assertRaisesRegex(ValueError, "mixed"):
                evidence.aggregate(root, root / "result.json")
            with self.assertRaises(FileNotFoundError): evidence.aggregate(root, root / "result.json")

    def test_tamper_changes_only_proof(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            before = [{"str": {"pre": 0, "str": "target"}, "in": 1},
                      {"thm": {"name": 1, "type": 2, "value": 3, "levelParams": [], "all": []}}]
            (p / "good").write_text("".join(json.dumps(x) + "\n" for x in before))
            tamper_export(p / "good", p / "bad", "target")
            after = [json.loads(x) for x in (p / "bad").read_text().splitlines()]
            self.assertEqual(after[0], before[0])
            self.assertEqual(after[1]["thm"]["type"], before[1]["thm"]["type"])
            self.assertNotEqual(after[1]["thm"]["value"], before[1]["thm"]["value"])


def command(argv, cwd, log, env=None, success=True):
    with log.open("w") as handle:
        r = subprocess.run([str(x) for x in argv], cwd=cwd, env=env, stdout=handle, stderr=subprocess.STDOUT)
    text = log.read_text(errors="replace")
    print(text, end="")
    stage.require((r.returncode == 0) == success, "unexpected process result: " + str(argv))
    return text, r.returncode


def audit_controls(prefix, work, out):
    work.mkdir(parents=True, exist_ok=False); out.mkdir(parents=True, exist_ok=True)
    (work / "DirectWindowAudit").mkdir()
    for source, target in (("AuditCore", "Core"), ("SmokeFixtures", "SmokeFixtures"), ("AuditSmoke", "Smoke")):
        shutil.copyfile(HERE / (source + ".lean"), work / "DirectWindowAudit" / (target + ".lean"))
    (work / "lakefile.toml").write_text('name = "DirectWindowControls"\n[[lean_lib]]\nname = "DirectWindowAudit"\nglobs = ["DirectWindowAudit.+"]\n')
    (work / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n")
    env = dict(os.environ, PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"],
               DIRECT_WINDOW_AUDIT_DIR=str((out / "audit").resolve()), LAKE_ARTIFACT_CACHE="false")
    text, _ = command([prefix / "bin/lake", "build", "DirectWindowAudit.Smoke"], work, out / "audit-controls.log", env)
    stage.require("DIRECT_WINDOW_AUDIT_CONTROLS_PASS" in text, "audit controls did not finish")
    # The additional policy is exercised by real Lean declarations.  In
    # particular, the forbidden endpoint is reached through an intermediate
    # definition, and an absent forbidden declaration must remain acceptable.
    (work / "DirectWindowAudit/RouteSmoke.lean").write_text('''import DirectWindowAudit.Core
import DirectWindowAudit.SmokeFixtures
open Lean Elab Command DirectWindowAudit DirectWindowFixtures
set_option maxHeartbeats 0 in
run_cmd
  audit ``good .fixture [] [] (some ``True)
    (forbidden := [Name.mkSimple "AbsentRouteFixture"])
  let mut rejected := false
  try
    audit ``hiddenEndpoint .fixture [] [] (forbidden := [``New.grh])
  catch ex =>
    let diagnostic ← ex.toMessageData.toString
    unless (diagnostic.splitOn "forbidden route dependency").length > 1 do
      throwError "route control failed for an unrelated reason: {diagnostic}"
    rejected := true
  unless rejected do throwError "transitive forbidden route dependency was accepted"
  logInfo "DIRECT_DISPLACEMENT_ROUTE_AUDIT_CONTROLS_PASS"
''')
    text, _ = command([prefix / "bin/lake", "env", "lean", "DirectWindowAudit/RouteSmoke.lean"],
                      work, out / "route-audit-controls.log", env)
    stage.require("DIRECT_DISPLACEMENT_ROUTE_AUDIT_CONTROLS_PASS" in text, "route audit controls did not finish")


def checker_controls(prefix, judge_prefix, exporter, work, out, route=routes.DEFAULT):
    selected = routes.profile(route)
    work.mkdir(parents=True, exist_ok=False); out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"], LAKE_ARTIFACT_CACHE="false")
    source_version = subprocess.check_output([str(prefix / "bin/lean"), "--version"], text=True).strip()
    judge_version = subprocess.check_output([str(judge_prefix / "bin/lean"), "--version"], text=True).strip()
    stage.require("version 4.33.1" in source_version and "version 4.36.0" in judge_version, "preflight toolchain mismatch")
    exporter_commit = subprocess.check_output(["git", "-C", str(exporter.parents[3]), "rev-parse", "HEAD"], text=True).strip()
    expected_exporter = json.loads((HERE / "SOURCE_LOCK.json").read_text())["exporter"]["commit"]
    stage.require(exporter_commit == expected_exporter, "preflight exporter source mismatch")
    settings = routes.comparator_config(selected)
    settings.update(challenge_module="PreflightChallenge", solution_module="PreflightSolution", theorem_names=["direct_window_preflight"])
    config = out / "preflight-config.json"; config.write_text(json.dumps(settings, indent=2) + "\n")
    challenge = work / "challenge"; challenge.mkdir()
    def setup(where, name, text):
        (where / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n")
        (where / "lakefile.toml").write_text('name = "Preflight"\n[[lean_lib]]\nname = "' + name + '"\n')
        (where / (name + ".lean")).write_text(text)
    def export(where, module, target, label):
        command([prefix / "bin/lake", "build", module], where, out / (label + "-build.log"), env)
        with target.open("wb") as handle, (out / (label + "-export.log")).open("wb") as errors:
            # Use exactly the judge's required primitive roots alongside the
            # fixture. Whole-Init exports include unrelated compiler-trust code.
            r = subprocess.run(stage.comparator_export_command(prefix / "bin/lake", exporter, module, settings),
                               cwd=where, env=env, stdout=handle, stderr=errors)
        stage.require(r.returncode == 0 and target.stat().st_size > 0, "preflight export failed")
    setup(challenge, "PreflightChallenge", "import Init\ntheorem direct_window_preflight : True := by sorry\n")
    challenge_export = work / "challenge.export"
    export(challenge, "PreflightChallenge", challenge_export, "challenge")
    clean = work / "clean"; clean.mkdir()
    setup(clean, "PreflightSolution", "import Init\ntheorem direct_window_preflight : True := True.intro\n")
    clean_export = work / "clean.export"
    export(clean, "PreflightSolution", clean_export, "clean")
    judge = work / "judge"; judge.mkdir()
    judge_env = dict(os.environ, PATH=str(judge_prefix / "bin") + os.pathsep + os.environ["PATH"])
    def judge_export(path, name, valid):
        text, rc = command([judge_prefix / "bin/lake", "comparator", "--config", config,
                           "--challenge-from-export", challenge_export, "--solution-from-export", path],
                          judge, out / (name + "-comparator.log"), judge_env, success=valid)
        stage.require(("Your solution is okay!" in text) == valid, "incorrect comparator disposition")
        return text, rc
    clean_text, _ = judge_export(clean_export, "clean", True)
    for kernel in ("Lean default", "Lean paranoid", "nanoda"):
        stage.require(kernel + " kernel accepts the solution" in clean_text, "missing clean kernel acceptance: " + kernel)
    cases = {
        "wrong-statement": "import Init\ntheorem direct_window_preflight : True ∧ True := ⟨True.intro, True.intro⟩\n",
        "extra-axiom": "import Init\naxiom direct_window_extra_axiom : True\ntheorem direct_window_preflight : True := direct_window_extra_axiom\n",
    }
    rejected = []
    for label, source in cases.items():
        path = work / label; path.mkdir(); setup(path, "PreflightSolution", source)
        target = work / (label + ".export"); export(path, "PreflightSolution", target, label)
        text, _ = judge_export(target, label, False)
        pattern = r"axiom" if label == "extra-axiom" else r"type|statement|mismatch|match"
        stage.require(re.search(pattern, text, re.I), "negative case failed for an unrelated reason")
        if label == "extra-axiom":
            stage.require("direct_window_extra_axiom" in text, "wrong axiom rejection")
        rejected.append(label)
    bad = work / "tampered.export"; tamper_export(clean_export, bad, "direct_window_preflight")
    text, rc = judge_export(bad, "tampered-export", False)
    validate_tampered_rejection(text, rc)
    rejected.append("tampered-export")
    (out / "preflight.json").write_text(json.dumps({"accepted_clean": True, "rejected": rejected,
        "source_version": source_version, "judge_version": judge_version, "exporter_commit": exporter_commit,
        "exporter_sha256": evidence.digest(exporter), "permitted_axioms": settings["permitted_axioms"],
        "external_kernels": settings["external_kernels"], **routes.identity(selected)}, indent=2) + "\n")
    print("DIRECT_WINDOW_CHECKER_CONTROLS_PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--checker", action="store_true")
    parser.add_argument("--source-prefix", type=Path)
    parser.add_argument("--judge-prefix", type=Path)
    parser.add_argument("--exporter", type=Path)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--route", choices=routes.CHOICES, default=routes.DEFAULT)
    args = parser.parse_args()
    if args.audit:
        audit_controls(args.source_prefix.resolve(), args.work.resolve(), args.out.resolve())
    elif args.checker:
        checker_controls(args.source_prefix.resolve(), args.judge_prefix.resolve(), args.exporter.resolve(),
                         args.work.resolve(), args.out.resolve(), args.route)
    else:
        unittest.main(argv=[sys.argv[0]], verbosity=2)
