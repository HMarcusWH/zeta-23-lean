#!/usr/bin/env python3
"""Focused fail-closed controls for the actual compact staging and receipts."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import tempfile
import unittest

import evidence
import stage


class CompactControls(unittest.TestCase):
    def setUp(self):
        self.policy = stage.read(stage.HERE / "SOURCE_POLICY.json")

    def test_exact_source_inventory(self):
        stage.validate_policy(self.policy)
        for change in (lambda p: p["modules"].pop(),
                       lambda p: p["modules"].append(p["modules"][0]),
                       lambda p: p.update(toolchain="leanprover/lean4:other"),
                       lambda p: p.update(strict_commit="0" * 40)):
            changed = copy.deepcopy(self.policy)
            change(changed)
            with self.assertRaises(ValueError):
                stage.validate_policy(changed)

    def test_source_bytes_and_unsafe_paths(self):
        row = self.policy["modules"][0]
        raw = (stage.HERE.parents[1] / row["path"]).read_bytes()
        stage.verify_row(row, raw)
        with self.assertRaises(ValueError):
            stage.verify_row(row, raw + b"\n")
        for path in ("../proof.lean", "/proof.lean", "a//b", "a/../b", "a b"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                stage.safe(path)

    def test_effective_source_detects_mutation(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "Proof.lean"
            source.write_text("theorem fixture : True := True.intro\n")
            before = stage.inventory(root)
            source.write_text("theorem fixture : False := by sorry\n")
            self.assertNotEqual(before, stage.inventory(root))
            source.unlink()
            source.symlink_to("/dev/null")
            with self.assertRaises(ValueError):
                stage.inventory(root)

    def test_exact_attempt_and_disposition(self):
        ident = {"head": "head", "tree": "tree", "run": "101", "attempt": "2"}
        job = {"schema": "COMPACT_WINDOW_JOB_V1", "role": "common", "result": "PASS", **ident}
        evidence.check_job(job, "common", ident)
        for key, value in (("head", "other"), ("tree", "other"), ("run", "100"),
                           ("attempt", "1"), ("role", "independent"),
                           ("result", "SKIPPED"), ("schema", "historical")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                evidence.check_job({**job, key: value}, "common", ident)

    def test_evidence_hashes_detect_tamper(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            path = root / "proof.json"
            path.write_text('{}\n')
            before = evidence.files(root)
            path.write_text('{"changed": true}\n')
            self.assertNotEqual(before, evidence.files(root))

    def test_root_and_comparator_inventory(self):
        roots = stage.read(stage.HERE / "ROOTS.json")
        self.assertEqual(tuple(roots["audited_roots"]), evidence.ROOTS)
        self.assertEqual(set(roots["permitted_axioms"]), evidence.AXIOMS)
        for route, module, theorem in (("windows", "CompactWindows", "compact_windows_rh"),
                                      ("displacement", "CompactDisplacement", "compact_displacement_rh")):
            config = stage.read(stage.HERE / f"comparator/{route}.json")
            self.assertEqual(config, {"challenge_module": module + "Challenge",
                                     "solution_module": module + "Solution",
                                     "theorem_names": [theorem],
                                     "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                                     "enable_nanoda": True})
            challenge = (stage.HERE / f"comparator/{module}Challenge.lean").read_text()
            self.assertIn("import Mathlib", challenge)
            self.assertIn(f"theorem {theorem} : RiemannHypothesis :=", challenge)
            self.assertNotIn("import Zeta23", challenge)


if __name__ == "__main__":
    unittest.main(verbosity=2)
