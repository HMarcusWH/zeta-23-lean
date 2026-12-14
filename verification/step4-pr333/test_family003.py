"""Fail-closed controls for source-only and stock Family 003 replay evidence."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import qualify_family003 as family


def stock_log():
    return "\n".join(
        f"info: {family.EXACT_MARKER}{root}\n"
        f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for root, _ in family.EXPECTED_ROOTS
    )


class Family003Controls(unittest.TestCase):
    def test_complete_stock_report(self):
        reports = family.stock_reports(stock_log())
        self.assertEqual(set(reports), {root for root, _ in family.EXPECTED_ROOTS})
        self.assertTrue(all(names == ["Classical.choice", "Quot.sound", "propext"]
                            for names in reports.values()))

    def test_missing_repeated_or_wrong_exact_root_is_rejected(self):
        original = stock_log()
        marker = family.EXACT_MARKER + family.PROOF
        for log in (
            original.replace("info: " + marker + "\n", ""),
            original + "\ninfo: " + marker,
            original.replace(marker, marker + "_specialized"),
            original + "\ninfo: " + family.EXACT_MARKER + "unexpected",
        ):
            with self.subTest(log=log[-100:]):
                with self.assertRaisesRegex(ValueError, "exact-type comparison"):
                    family.stock_reports(log)

    def test_missing_duplicate_or_unapproved_axioms_are_rejected(self):
        original = stock_log()
        line = f"'{family.PROOF}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for log in (
            original.replace(line, ""),
            original + "\n" + line,
            original.replace(line, line.replace("Quot.sound", "sorryAx")),
            original.replace(line, line.replace("Quot.sound", "Axiom.assumed_nonvanishing")),
            original.replace(line, line.replace("Quot.sound", "Classical.choice")),
        ):
            with self.subTest(log=log[-100:]):
                with self.assertRaisesRegex(ValueError, "nonstandard axioms"):
                    family.stock_reports(log)

    def test_rigid_probes_name_all_five_independent_definitions(self):
        probe = family.exact_type_probe()
        self.assertEqual(probe.count(family.EXACT_MARKER), 5)
        for root, name in family.EXPECTED_ROOTS:
            self.assertIn(f"example : Step4Family003Expected.{name} := @{root}", probe)
            self.assertIn(f'Lean.logInfo "{family.EXACT_MARKER}{root}"', probe)
        self.assertNotIn("SevenEighthsNonvanishing", probe)

    def test_fixture_uses_preserved_definition_sources(self):
        data = family.expected_source().decode()
        self.assertIn("¬ (χ = 1 ∧ s = 1)", data)
        self.assertIn("∀ {q : ℕ} [NeZero q]", data)
        self.assertIn("_root_.DirichletCharacter.LFunction χ s ≠ 0", data)
        self.assertIn("∀ A ∈ Set.Icc 0 (Real.exp T)", data)
        self.assertNotIn("import " + family.RECEIVER, data)
        self.assertNotIn("import " + family.CLOSED_RECEIVER, data)

    def test_source_only_never_calls_compiler_or_writes_stock_acceptance(self):
        with tempfile.TemporaryDirectory() as directory:
            stage, out = Path(directory) / "stage", Path(directory) / "out"
            record = {"source_count": 2, "source_counts_by_library": {"OAI": 2}}
            with patch.object(family, "fetch_upstream", return_value=({}, record)), \
                    patch.object(family, "verify_upstream_sources"), \
                    patch.object(family, "identity", return_value={"head": "source-fixture"}), \
                    patch.object(family, "toolchain") as compiler, \
                    patch.object(family, "run") as run, \
                    patch.object(family, "build_module") as build, \
                    patch("builtins.print"):
                family.rehearse_sources(stage, out)
            compiler.assert_not_called()
            run.assert_not_called()
            build.assert_not_called()
            result = json.loads((out / "family003-source-only.json").read_text())
            self.assertEqual(result["status"], "PASS_SOURCE_REHEARSAL_ONLY")
            self.assertFalse(result["proof_acceptance"])
            self.assertFalse(result["proof_authority"])
            self.assertFalse(result["canonical_admission"])
            for gate in ("stock_exact_types_and_axioms", "dependency_closure",
                         "independent_repeat", "alternate_kernel"):
                self.assertEqual(result[gate], "NOT_RUN")
            self.assertFalse((out / "family003-selector.json").exists())

    def test_unregistered_source_import_fails_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            libraries = {"OAI": Path(directory)}
            source = family.module_path(libraries, family.PROOF_MODULE)
            source.parent.mkdir(parents=True)
            source.write_text("import Unpinned.Nonvanishing\n")
            with self.assertRaisesRegex(ValueError, "unregistered import"):
                family.source_closure(libraries)

    def test_source_only_refuses_existing_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            stage, out = Path(directory) / "stage", Path(directory) / "out"
            (stage / ".family003").mkdir(parents=True)
            with self.assertRaisesRegex(ValueError, "working directory already exists"):
                family.rehearse_sources(stage, out)


if __name__ == "__main__":
    unittest.main()
