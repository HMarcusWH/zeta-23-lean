"""Fail-closed controls for final-head geometry qualification (no Lean receipt)."""

import copy
import importlib.util
import json
from pathlib import Path
import re
import tempfile
from types import SimpleNamespace
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("geometry_qualify_controls", HERE / "qualify.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


class GeometryGateControls(unittest.TestCase):
    def test_inventory_preserves_denominators_and_actual_root_mapping(self):
        inventory = json.loads((HERE / "ROOTS.json").read_text())
        rows = inventory["roots"]
        self.assertEqual(len(rows), inventory["root_count"])
        self.assertEqual(len({r["root"] for r in rows}), 29)
        self.assertEqual(len([r for r in rows if r["scope"] == "generic"]), 12)
        for scope, cfg in gate.SCOPES.items():
            expected = {(r, m, cfg["fixture_namespace"] + t) for r, m, t in cfg["rows"]}
            actual = {(r["root"], r["module"], r["expected"]) for r in rows if r["scope"] == scope}
            self.assertEqual(actual, expected)
        self.assertEqual(inventory["original_contract_discharge"], [])
        self.assertEqual(inventory["S34.08"], "OPEN_ORIGINAL_COMPARISON_NOT_DISCHARGED")

    def test_exact_reports_reject_omission_duplicate_and_wrong_root(self):
        roots = ["Scope.one", "Scope.two"]
        good = "EXACT\nBINDER Scope.one 3\nEXACT\nBINDER Scope.two 4\n"
        self.assertEqual(gate.exact_reports(good, roots, "EXACT", "BINDER"),
                         {"Scope.one": 3, "Scope.two": 4})
        for bad in (good.replace("EXACT\n", "", 1), good + "EXACT\n",
                    good.replace("Scope.two", "Scope.one"), good.replace("Scope.two", "Scope.unknown")):
            with self.assertRaises(ValueError):
                gate.exact_reports(bad, roots, "EXACT", "BINDER")

    def test_foreign_head_tree_or_effective_source_cannot_pass(self):
        original = {"head": "a" * 40, "tree": "b" * 40, "sources": {"Actual.lean": "c" * 64}}
        gate.validate_stage_receipt(original, original["sources"], original["head"], original["tree"])
        for key in ("head", "tree", "sources"):
            bad = copy.deepcopy(original)
            bad[key] = {} if key == "sources" else "d" * 40
            with self.assertRaises(ValueError):
                gate.validate_stage_receipt(bad, original["sources"], original["head"], original["tree"])

    def test_s34_original_join_is_not_relabelled(self):
        rows = gate.SCOPES["s34"]["rows"]
        self.assertEqual(len(rows), 3)
        self.assertEqual(len({r for r, _, _ in rows}), 3)
        self.assertEqual(rows[-1][0], gate.S34 + "joint_short_completion_compatibility")
        self.assertFalse(any("joint_short_completion_receipt_target" in r for r, _, _ in rows))
        self.assertEqual(gate.SCOPES["s34"]["fixture_blob"], "fb99ae6cd123bb939c4eb4deea38ab2530331893")

    def test_scalar_scope_preserves_all_five_roots_and_source_fixture_pins(self):
        cfg = gate.SCOPES["scalar"]
        self.assertEqual(len(cfg["rows"]), 5)
        self.assertEqual({target for _, _, target in cfg["rows"]},
                         {"CommonPrice", "QuotientRankCap", "PriceEquality", "IndexCap", "Remainder"})
        self.assertEqual(cfg["fixture_blob"], "c13e87fac41ef576df235bab754c906253cab30b")
        self.assertEqual(gate.blob((gate.REPO / cfg["fixture"]).read_bytes()), cfg["fixture_blob"])
        for path, expected in cfg["frozen_candidates"].items():
            self.assertEqual(expected, "ff474133b3bb5353178a3df870ba49bc24754b33")
            self.assertEqual(gate.blob((gate.REPO / path).read_bytes()), expected)
        self.assertEqual(cfg["freeze"], "5793b631385bc572190119453e1bfef29d4703e1")

    def test_m55_fixture_is_literal_supplemental_and_pretest_uniform(self):
        cfg = gate.SCOPES["m55"]
        self.assertIsNone(cfg["freeze"])
        self.assertEqual(len(cfg["rows"]), 3)
        text = (HERE / "expected/M55ActualExpected.lean").read_text()
        imported = gate.imports(text)
        self.assertNotIn(gate.CONT + "M55ExplicitClearing", imported)
        self.assertNotIn(gate.CONT + "M55ActualInvariants", imported)
        self.assertNotIn("D.m55StepClearer", text)
        body = text.split("def LocalInvariantSupply : Prop :=", 1)[1]
        self.assertLess(body.index("∃ N : ℕ"), body.index("∀ {ϑ : D.MFoldTwist}"))
        self.assertIn("D.x ^ 99 * D.b ^ 2", body)

    def test_s34_original_source_comparison_preserves_mapping_and_witnesses(self):
        cfg = gate.S34_JOIN
        self.assertEqual(cfg["root"], gate.S34 + "joint_short_completion_receipt")
        self.assertEqual(cfg["module"], gate.S34 + "JointCoverageCompletion")
        literal = (HERE / "expected/S34SourceJoinExpected.lean").read_text()
        self.assertEqual(gate.imports(literal), [gate.CONT + "M49TaggedReceiptData"])
        self.assertNotIn("import " + cfg["module"], literal)
        self.assertNotIn("TaggedJointCompletion", literal)
        self.assertIn("def LiteralWitness {P : Parameters}", literal)
        self.assertIn("let s := r.prefix", literal)
        self.assertIn("let c := r.completion", literal)
        self.assertIn("def WithoutSuppliedTag", literal)
        self.assertIn("∃ r : M49TaggedReceipt D", literal)
        helpers = SimpleNamespace(BINDERS="", binder_check=lambda root, target: "")
        text, nominal, current, expected = gate.source_join_probe(lambda root, target: "", helpers)
        self.assertIn("∀ {P : Parameters}", text)
        self.assertIn("#check @" + cfg["root"], text)
        self.assertIn(".contains `" + cfg["advertised_target"], text)
        self.assertIn("S34_ORIGINAL_ADVERTISED_TARGET_ABSENT", text)
        self.assertEqual(current, gate.S34 + "joint_short_completion_compatibility")
        self.assertTrue(expected.endswith("ExplicitConditional"))

    def test_comparator_population_and_forbidden_solution(self):
        with tempfile.TemporaryDirectory() as temporary:
            out = Path(temporary)
            rows = [("Actual.a", "Actual.Module", "Expected.A"),
                    ("Actual.b", "Actual.Module", "Expected.B")]
            result = gate.write_comparator(out, rows, ["Expected.Module"], "control")
            cfg = json.loads((out / "comparator.json").read_text())
            invalid = json.loads((out / "invalid-comparator.json").read_text())
            self.assertEqual(len(cfg["theorem_names"]), 2)
            self.assertEqual(cfg["theorem_names"], invalid["theorem_names"])
            self.assertEqual(set(cfg["permitted_axioms"]), {"propext", "Classical.choice", "Quot.sound"})
            self.assertNotIn("sorryAx", cfg["permitted_axioms"])
            self.assertIn("@Actual.a", (out / "GeometrySolution.lean").read_text())
            self.assertNotIn("by sorry", (out / "GeometrySolution.lean").read_text())
            self.assertIn("by sorry", (out / "GeometryInvalid.lean").read_text())
            self.assertEqual(set(result["files"]), {"GeometryChallenge.lean", "GeometrySolution.lean",
                "GeometryInvalid.lean", "comparator.json", "invalid-comparator.json"})

    def test_all_scope_comparator_aliases_are_valid_lean_identifiers(self):
        with tempfile.TemporaryDirectory() as temporary:
            base = Path(temporary)
            for scope in [*gate.SCOPES, "generic"]:
                out = base / scope
                out.mkdir()
                rows = [("Actual.a", "Actual.Module", "Expected.A")]
                result = gate.write_comparator(out, rows, ["Expected.Module"], scope)
                alias, = result["aliases"]
                self.assertTrue(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", alias))
                self.assertEqual(alias, "pr333_geometry_" + scope.replace("-", "_") + "_0")
                for name in ("GeometryChallenge", "GeometrySolution", "GeometryInvalid"):
                    self.assertIn("theorem " + alias + " :", (out / (name + ".lean")).read_text())
            for bad in ("invalid.scope", "invalid scope", "\"quoted\"", "0leading"):
                with self.assertRaisesRegex(ValueError, "Lean comparator identifier"):
                    gate.write_comparator(base, rows, ["Expected.Module"], bad)

    def test_generic_repeats_use_stable_paths_and_archive_fresh_raw_objects(self):
        with tempfile.TemporaryDirectory() as temporary:
            base = Path(temporary)
            work, out = base / "work", base / "out"
            work.mkdir(); out.mkdir()
            called = []
            def qualify(repo, head, active, output, support, fresh, lean, cache, fixture):
                self.assertFalse(active.exists())
                self.assertFalse(output.exists())
                self.assertTrue(fresh)
                active.mkdir(); output.mkdir()
                objects = active / "objects"
                objects.mkdir()
                # Model the exact observed issue: the object retains its source
                # filename. We compare raw bytes, without normalizing them.
                (objects / "Candidate.olean").write_bytes(
                    b"raw-object-source:" + str(active / "source/Candidate.lean").encode())
                called.append(active)
            runner = SimpleNamespace(qualify=qualify)
            for number in (1, 2):
                gate.run_generic_pass(runner, base, "head", work, out, number, base / "lean", base / "cache")
                self.assertFalse((work / "active").exists())
                self.assertTrue((work / ("run-" + str(number)) / "objects/Candidate.olean").is_file())
            self.assertEqual(called, [work / "active", work / "active"])
            self.assertEqual(gate.digest(work / "run-1/objects/Candidate.olean"),
                             gate.digest(work / "run-2/objects/Candidate.olean"))
            with self.assertRaisesRegex(ValueError, "must be fresh"):
                gate.run_generic_pass(runner, base, "head", work, out, 1, base / "lean", base / "cache")

    def test_failed_generic_pass_is_not_archived_or_reused(self):
        with tempfile.TemporaryDirectory() as temporary:
            base = Path(temporary)
            work, out = base / "work", base / "out"
            work.mkdir(); out.mkdir()
            def fail(repo, head, active, *args):
                active.mkdir()
                (active / "failure-evidence").write_text("preserve")
                raise RuntimeError("inner verification failed")
            runner = SimpleNamespace(qualify=fail)
            with self.assertRaisesRegex(RuntimeError, "inner verification failed"):
                gate.run_generic_pass(runner, base, "head", work, out, 1, base / "lean", base / "cache")
            self.assertEqual((work / "active/failure-evidence").read_text(), "preserve")
            self.assertFalse((work / "run-1").exists())
            with self.assertRaisesRegex(ValueError, "must be fresh"):
                gate.run_generic_pass(runner, base, "head", work, out, 2, base / "lean", base / "cache")

    def test_import_failure_is_not_an_expected_negative(self):
        with tempfile.TemporaryDirectory() as temporary:
            out = Path(temporary)
            commands = gate.Commands(out, out)
            with self.assertRaisesRegex(ValueError, "required reason"):
                commands.run("missing-import", ["python3", "-c",
                    "import sys; print('unknown module prefix', file=sys.stderr); sys.exit(1)"],
                    reject="M27 exact elaborated type mismatch")
            commands.run("exact-rejection", ["python3", "-c",
                "import sys; print('M27 exact elaborated type mismatch', file=sys.stderr); sys.exit(1)"],
                reject="M27 exact elaborated type mismatch")

    def test_kernel_negative_rejects_crashes_import_errors_and_success(self):
        with tempfile.TemporaryDirectory() as temporary:
            out = Path(temporary)
            commands = gate.Commands(out, out)
            for i, (code, message) in enumerate(((1, "unknown import sorryAx"),
                    (2, "forbidden axiom sorryAx"),
                    (1, "forbidden axiom sorryAx\nYour solution is okay!"),
                    (0, "forbidden axiom sorryAx"))):
                with self.assertRaisesRegex(ValueError, "forbidden-axiom rejection"):
                    commands.run("bad-kernel-negative-" + str(i), ["python3", "-c",
                        "import sys; print(" + repr(message) + "); sys.exit(" + str(code) + ")"],
                        kernel_reject=True)
            commands.run("valid-kernel-negative", ["python3", "-c",
                "import sys; print('forbidden axiom sorryAx'); sys.exit(1)"], kernel_reject=True)


if __name__ == "__main__":
    unittest.main()
