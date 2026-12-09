"""Source-generation controls, including deliberate registry/hash mutations.

These tests never execute Lean and are not proof qualification receipts.
"""

import copy
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("r2_probe_generator_controls", HERE / "generate_probes.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
REPO = HERE.parents[2]


class ProbeSourceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = HERE / "SUPPLEMENTAL_ROOTS.json"
        cls.record = json.loads(cls.path.read_text())
        cls.helper = gate.load_comparator(REPO)

    def test_exact_registry_source_and_original_population(self):
        gate.validate_registry(self.record, REPO)
        self.assertEqual(len(self.record["roots"]), 61)
        self.assertEqual(sum(r["kind"] == "new_theorem_candidate" for r in self.record["roots"]), 58)
        self.assertEqual(self.record["original_contract_discharge"], [])
        self.assertEqual(len(self.record["fixtures"]), 19)

    def test_missing_duplicate_or_relabelled_root_rejected(self):
        for mutation in ("missing", "duplicate", "existing_as_new", "duplicate_id"):
            bad = copy.deepcopy(self.record)
            if mutation == "missing":
                bad["roots"].pop()
            elif mutation == "duplicate":
                bad["roots"][-1]["root"] = bad["roots"][0]["root"]
            elif mutation == "existing_as_new":
                bad["roots"][0]["kind"] = "new_theorem_candidate"
            else:
                bad["roots"][-1]["id"] = bad["roots"][0]["id"]
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                gate.validate_registry(bad, REPO, check_files=False)

    def test_admission_axiom_or_original_denominator_changes_rejected(self):
        for key, value in (("proof_acceptance", True), ("original_contract_units", 187),
                           ("original_expected_files", 137), ("original_registries", 6),
                           ("independent_supplier_admitted", True),
                           ("allowed_axioms", ["propext", "Classical.choice", "Quot.sound", "sorryAx"]),
                           ("claim_status", ["RH_PROVED"])):
            bad = copy.deepcopy(self.record)
            bad[key] = value
            with self.subTest(field=key), self.assertRaises(ValueError):
                gate.validate_registry(bad, REPO, check_files=False)

    def test_changed_fixture_bytes_and_wrong_blob_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            repo = Path(temporary).resolve()
            path = repo / "Expected.lean"
            original = b"def Expected : Prop := True\n"
            path.write_bytes(original)
            self.assertEqual(gate.validate_binding(repo, "Expected.lean", gate.digest(original),
                                                   gate.blob(original)), original)
            with self.assertRaisesRegex(ValueError, "Git blob"):
                gate.validate_binding(repo, "Expected.lean", gate.digest(original), "0" * 40)
            path.write_bytes(b"def Expected : Prop := False\n")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                gate.validate_binding(repo, "Expected.lean", gate.digest(original), gate.blob(original))

    def test_fixture_alias_or_scope_membership_mutations_rejected(self):
        for kind in ("alias", "members", "historical"):
            bad = copy.deepcopy(self.record)
            if kind == "alias":
                bad["roots"][0]["fixture_module"] = "Wrong.Fixture"
            elif kind == "members":
                bad["scopes"]["gwin-decay"]["root_ids"].reverse()
            else:
                bad["fixtures"][0]["historical_original_registry_fixture"] = True
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                gate.validate_registry(bad, REPO, check_files=False)

    def test_generation_copies_exact_fixtures_and_all_named_comparisons(self):
        with tempfile.TemporaryDirectory() as temporary:
            out = Path(temporary) / "fresh"
            result = gate.generate(self.record, self.path, REPO, out,
                                   sorted(self.record["scopes"]))
            self.assertEqual(result["root_count"], 61)
            self.assertFalse(result["proof_acceptance"])
            self.assertEqual(result["stock_checks"], 0)
            self.assertEqual(result["composed_qualification"], "NOT_RUN")
            for fixture in self.record["fixtures"]:
                copied = out / "source" / (fixture["module"].replace(".", "/") + ".lean")
                self.assertEqual(copied.read_bytes(), (REPO / fixture["path"]).read_bytes())
            for scope in self.record["scopes"]:
                source = (out / "source/R2Probe" / ("Check" + gate.module_stem(scope) + ".lean")).read_text()
                for root in (r for r in self.record["roots"] if r["scope"] == scope):
                    self.assertIn("example : " + root["expected"] + " := @" + root["root"], source)
                    self.assertIn('Lean.logInfo "' + self.helper.TYPE_MARKER + " " + root["root"] + '"', source)
                    self.assertIn('Lean.logInfo "' + self.helper.BINDER_MARKER + " " + root["root"] + '"', source)
                    self.assertIn("#print axioms " + root["root"], source)
                self.assertIn("c.numLevelParams == e.numLevelParams", source)
                self.assertNotIn("by sorry", source)

    def test_narrow_scope_does_not_import_unselected_candidate_modules(self):
        with tempfile.TemporaryDirectory() as temporary:
            out = Path(temporary) / "narrow"
            result = gate.generate(self.record, self.path, REPO, out, ["gwin-decay"])
            self.assertEqual(result["root_count"], 2)
            self.assertEqual(result["compilation_order"]["2_candidate_modules"],
                             ["Zeta23.Step4Compression.Analytic.GWIN.FixedModulusDecay"])
            self.assertEqual(len(result["compilation_order"]["1_independent_expected_modules"]), 1)
            self.assertEqual(len(result["compilation_order"]["4_exact_type_binder_axiom_consumers"]), 1)

    def test_candidate_order_respects_real_import_dependencies(self):
        plan = gate.candidate_build_plan(self.record, REPO, self.record["roots"])
        ordered = plan["ordered_modules"]
        for module, dependencies in plan["registered_dependencies"].items():
            for dependency in dependencies:
                with self.subTest(module=module, dependency=dependency):
                    self.assertLess(ordered.index(dependency), ordered.index(module))
        prefix = "Zeta23Arithmetic.Research.Step4Compression."
        for support, dependent in (
                ("Continuation.M47FrameRank", "Continuation.M47ActualRowRank"),
                ("Continuation.M48PhysicalIndexTransfer", "Continuation.M48PhysicalIndexExamples"),
                ("S34Plus.SelectedClearanceScalar", "S34Plus.SelectedClearanceObstruction"),
                ("S34Plus.SelectedDiagonalPrice", "S34Plus.SelectedClearanceObstruction")):
            self.assertLess(ordered.index(prefix + support), ordered.index(prefix + dependent))

    def test_narrow_scope_includes_required_support_without_extra_comparisons(self):
        with tempfile.TemporaryDirectory() as temporary:
            out = Path(temporary) / "narrow"
            result = gate.generate(self.record, self.path, REPO, out, ["s2-endpoint-actual"])
            support = "Zeta23.Step4Compression.Weighted.S2.EndpointResidueControl"
            target = "Zeta23.Step4Compression.Weighted.S2.SelectedPrimeEndpoint"
            ordered = result["compilation_order"]["2_candidate_modules"]
            self.assertEqual(result["root_count"], 3)
            self.assertEqual(result["candidate_build_plan"]["requested_modules"], [target])
            self.assertEqual(result["candidate_build_plan"]["support_modules"], [support])
            self.assertLess(ordered.index(support), ordered.index(target))
            self.assertEqual(len(result["compilation_order"]["1_independent_expected_modules"]), 1)
            self.assertEqual(len(result["compilation_order"]["4_exact_type_binder_axiom_consumers"]), 1)
            self.assertFalse(result["proof_acceptance"])
            self.assertEqual(result["stock_checks"], 0)

    def test_actual_fixtures_record_baseline_prerequisites_without_own_candidates(self):
        rows = [r for r in self.record["roots"] if r["scope"] == "physical-transfer"]
        plan = gate.candidate_build_plan(self.record, REPO, rows)
        prefix = "Zeta23Arithmetic.Research.Step4Compression.Continuation."
        self.assertEqual(plan["fixture_candidate_prerequisites"]["R2Expected.F002"],
                         [prefix + "M47ActualRowRank", prefix + "M47FrameRank"])
        self.assertEqual(plan["fixture_candidate_prerequisites"]["R2Expected.F001"], [])
        self.assertTrue(set(plan["support_modules"]) >=
                        {prefix + "M47ActualRowRank", prefix + "M47FrameRank"})

    def test_transitive_project_helpers_cycles_and_candidate_importing_fixtures(self):
        with tempfile.TemporaryDirectory() as temporary:
            repo = Path(temporary).resolve()
            (repo / "Mock").mkdir()
            (repo / "Mock/Target.lean").write_text("import Mock.Helper\n")
            (repo / "Mock/Helper.lean").write_text("/- import Mock.Ghost /- nested -/ -/\nimport Mock.Support\n")
            (repo / "Mock/Support.lean").write_text("import Lean\n")
            (repo / "Expected.lean").write_text("import Lean\ndef Expected : Prop := True\n")
            rows = [{"module": module, "source": module.replace(".", "/") + ".lean",
                     "source_sha256": "test", "source_blob": "test", "fixture": "Expected.lean"}
                    for module in ("Mock.Target", "Mock.Support")]
            record = {"roots": rows, "fixtures": [{"path": "Expected.lean", "module": "Mock.Expected"}]}
            plan = gate.candidate_build_plan(record, repo, rows[:1])
            self.assertEqual(plan["ordered_modules"], ["Mock.Support", "Mock.Target"])
            self.assertEqual(plan["support_modules"], ["Mock.Support"])
            (repo / "Mock/Support.lean").write_text("import Mock.Target\n")
            with self.assertRaisesRegex(ValueError, "import cycle"):
                gate.candidate_build_plan(record, repo, rows[:1])
            (repo / "Mock/Support.lean").write_text("import Lean\n")
            (repo / "Expected.lean").write_text("import Mock.Helper\n")
            with self.assertRaisesRegex(ValueError, "fixture imports its candidate"):
                gate.candidate_build_plan(record, repo, rows)

    def test_controls_require_intended_proposition_binder_and_universe_failures(self):
        controls = gate.control_sources(self.helper)
        self.assertEqual(len(controls), 5)
        self.assertIsNone(controls["Positive"][1])
        self.assertEqual(controls["WrongProposition"][1], self.helper.TYPE_FAILURE)
        self.assertEqual(controls["ExtraHypothesis"][1], self.helper.TYPE_FAILURE)
        self.assertEqual(controls["ImplicitBinder"][1], self.helper.BINDER_FAILURE)
        self.assertEqual(controls["UniverseArity"][1], "M27 rigid universe arity mismatch")
        self.assertIn("def Extra : Prop := True → Expected", controls["ExtraHypothesis"][0])
        self.assertIn("∀ {P : Prop}", controls["ImplicitBinder"][0])
        self.assertIn("theorem polymorphic (α : Type u) (x : α) : x = x := rfl",
                      controls["UniverseArity"][0])

    def test_unsafe_paths_overwrites_and_unrecognized_scopes_rejected(self):
        for path in ("../Expected.lean", "/tmp/Expected.lean", "Expected/../Changed.lean"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                gate.source_path(REPO, path)
        with tempfile.TemporaryDirectory() as temporary:
            out = Path(temporary) / "fresh"
            for scopes in ([], ["unknown"], ["gwin-decay", "gwin-decay"]):
                with self.subTest(scopes=scopes), self.assertRaises(ValueError):
                    gate.generate(self.record, self.path, REPO, out, scopes)
            out.mkdir()
            with self.assertRaisesRegex(ValueError, "new directory"):
                gate.generate(self.record, self.path, REPO, out, ["gwin-decay"])


if __name__ == "__main__":
    unittest.main()
