#!/usr/bin/env python3
"""Rejection tests for the narrow runner, not simulated proof acceptance."""

import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

import verify_foundations as check


SOURCE = check.NATIVE + "ExactPrefixEnergy/Source.lean"
REPAIR = check.NATIVE + "ExactPrefixEnergy/Repair.lean"
FIXTURE = check.HERE + "/Round8SourceExpected.lean"
ROOT = "Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawWeight_prefix"
BASELINE = "1" * 40


def registry():
    return {"schema": check.SCHEMA, "baseline": BASELINE, "lean": check.LEAN,
            "mathlib": check.MATHLIB, "proof_acceptance": False, "closed_work_packages": [],
            "modules": [{"path": SOURCE, "sha256": "0" * 64}],
            "fixtures": [{"path": FIXTURE, "sha256": "0" * 64}],
            "roots": [{"name": ROOT, "source": SOURCE, "fixture": FIXTURE}]}


class Rejections(unittest.TestCase):
    def test_registry_epoch_and_admission_mutations(self):
        for key, value in (("baseline", "2" * 40), ("lean", "leanprover/lean4:stable"),
                           ("mathlib", "2" * 40), ("proof_acceptance", True),
                           ("closed_work_packages", ["P10"]), ("roots", [])):
            with self.subTest(key=key):
                candidate = registry(); candidate[key] = value
                with self.assertRaises(ValueError):
                    check.validate_registry(candidate, BASELINE)

    def test_duplicate_registry_json_key(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "scope.json"
            path.write_text('{"schema":"first","schema":"second"}')
            with self.assertRaisesRegex(ValueError, "duplicate JSON"):
                check.read_json(path)

    def test_duplicate_and_escaped_scope(self):
        candidate = registry()
        candidate["modules"].append(copy.deepcopy(candidate["modules"][0]))
        with self.assertRaisesRegex(ValueError, "duplicate module"):
            check.validate_registry(candidate, BASELINE)
        for path in ("../outside.lean", "/tmp/outside.lean", "a/../outside.lean", "a\\outside.lean"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                check.relative_path(path)

    def test_active_trust_shortcuts_rejected(self):
        for command in ("theorem bad : False := by sorry", "theorem bad : False := by admit",
                        "axiom bad : False", "unsafe def x : Nat := 0", "#eval 1",
                        "set_option debug.skipKernelTC true", "elab \"hidden\" : tactic => pure ()"):
            with self.subTest(command=command), self.assertRaises(ValueError):
                check.inspect_lean("import Mathlib.Data.Real.Basic\n" + command, set())

    def test_comments_are_not_treated_as_code(self):
        source = ('import Mathlib.Data.Real.Basic\n'
                  '/- outer axiom /- nested sorry -/ admit -/\n'
                  '-- import Zeta23.Unapproved\n'
                  'def documentation : String := "axiom sorry"\n')
        self.assertEqual(check.inspect_lean(source, set()), ["Mathlib.Data.Real.Basic"])

    def test_read_only_print_axioms_is_allowed(self):
        source = "import Mathlib.Data.Real.Basic\n#print axioms " + ROOT + "\n"
        self.assertEqual(check.inspect_lean(source, set(), {ROOT}), ["Mathlib.Data.Real.Basic"])
        with self.assertRaisesRegex(ValueError, "unexpected Lean command"):
            check.inspect_lean(source, set(), set())
        with self.assertRaisesRegex(ValueError, "unexpected Lean command"):
            check.inspect_lean("import Mathlib.Data.Real.Basic\n#check True\n", set(), {ROOT})
        with self.assertRaises(ValueError):
            check.inspect_lean("import Mathlib.Data.Real.Basic\naxioms bad : False\n", set())

    def test_project_import_and_multiline_import_rejected(self):
        for text in ("import Zeta23.RHReference.Terminal\n", "import Zeta23Arithmetic.Main\n",
                     "import OAI.NumberTheory.ExtendedRiemannHypothesis.Main\n",
                     "import\n  Mathlib.Data.Real.Basic\n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                check.inspect_lean(text, set())

    def test_source_mutation_does_not_refresh_registry(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            data = registry()
            for entry in data["modules"] + data["fixtures"]:
                path = root / entry["path"]; path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("import Mathlib.Data.Real.Basic\n")
                entry["sha256"] = check.sha(path)
            check.authenticate_source(root, data)
            (root / SOURCE).write_text("import Mathlib.Data.Real.Basic\nexample : True := by trivial\n")
            with self.assertRaisesRegex(ValueError, "hash mismatch"):
                check.authenticate_source(root, data)

    def test_import_cycle_rejected(self):
        data = registry()
        data["modules"].append({"path": REPAIR, "sha256": "0" * 64})
        names = {path: path[:-5].replace("/", ".") for path in (SOURCE, REPAIR)}
        sources = {SOURCE: {"imports": [names[REPAIR]]}, REPAIR: {"imports": [names[SOURCE]]}}
        with self.assertRaisesRegex(ValueError, "cycle"):
            check.module_order(data, sources)

    def test_overlapping_private_paths_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            for stage, out in ((base / "stage", base / "stage"),
                               (base / "stage", base / "stage/out"),
                               (base / "out/stage", base / "out")):
                with self.subTest(stage=stage, out=out), self.assertRaisesRegex(ValueError, "overlap"):
                    check.validate_fresh_paths(stage, out, base / "repo", base / "overlay")

    def test_axiom_report_rejects_custom_missing_and_duplicate_roots(self):
        good = f"'{ROOT}' depends on axioms: [propext, Quot.sound]\n"
        self.assertEqual(check.parse_axioms(good, [ROOT])[ROOT], ["propext", "Quot.sound"])
        for text in (good.replace("Quot.sound", "sorryAx"), good.replace("Quot.sound", "Local.fake"),
                     "", good + good):
            with self.subTest(text=text), self.assertRaises(ValueError):
                check.parse_axioms(text, [ROOT])

    def test_negative_diagnostic_requires_the_intended_type_error(self):
        filename, theorem, line = "negative.lean", "rawWeight_prefix", 5
        good = (f"{filename}:{line}:2: error: Type mismatch\n  {theorem} J d o e hd hdJ\n"
                "has type\n  original\nbut is expected to have type\n  changed\n")
        self.assertEqual(check.validate_negative_diagnostic(good, filename, line, theorem, 1)["status"],
                         "PASS_EXPECTED_TYPE_REJECTION")
        mutations = [(good, 0), (good, 124), (good.replace(":5:", ":1:"), 1),
                     (good.replace("Type mismatch", "unknown identifier"), 1),
                     (good + "unknown module prefix\n", 1),
                     (good.replace(theorem, "another_theorem"), 1),
                     (good + f"{filename}:2:0: error: unknown identifier\n", 1),
                     ("missing object file\n", 1)]
        for log, code in mutations:
            with self.subTest(log=log, code=code), self.assertRaises(ValueError):
                check.validate_negative_diagnostic(log, filename, line, theorem, code)

    def test_actual_failed_process_retains_exit_and_log(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            record = {"status": "RUNNING", "commands": []}
            commands = check.Commands(out, record, None)
            with self.assertRaisesRegex(ValueError, "command failed"):
                commands.run("negative-control", [sys.executable, "-c",
                             "print('actual negative control'); raise SystemExit(17)"], out)
            retained = json.loads((out / "result.json").read_text())
            self.assertEqual(retained["commands"][0]["exit_code"], 17)
            log = out / retained["commands"][0]["log"]
            self.assertIn("actual negative control", log.read_text())
            self.assertEqual(check.sha(log), retained["commands"][0]["log_sha256"])


if __name__ == "__main__":
    unittest.main()
