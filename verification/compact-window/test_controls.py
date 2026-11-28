#!/usr/bin/env python3
"""Focused fail-closed controls for the actual compact staging and receipts."""
from __future__ import annotations

import copy
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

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

    def complete_matrix_fixture(self, root):
        """Exercise the real aggregator with synthetic, explicitly scoped receipts."""
        ident = {"head": "fixture-head", "tree": "fixture-tree", "run": "101", "attempt": "2"}
        environment = {"SOURCE_SHA": ident["head"], "GITHUB_RUN_ID": ident["run"],
                       "GITHUB_RUN_ATTEMPT": ident["attempt"]}
        paths = {role: root / f"compact-window-{role}-101-2" for role in evidence.ROLES}
        for role, directory in paths.items():
            for name in evidence.required_files(role):
                path = directory / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("synthetic aggregation control only\n")
            evidence.write(directory / "source.json", {"schema": "COMPACT_WINDOW_STAGE_V1", **ident})
            for name in ("strict/source.json", "strict/r7-source.json"):
                evidence.write(directory / name, {"fixture": "same historical source"})
            if role in ("common", "independent"):
                for name in evidence.ROOTS:
                    evidence.write(directory / f"audit/{name}.json", {
                        "schema": "COMPACT_WINDOW_AUDIT_V1", "root": name,
                        "axioms": ["propext"], "count": 1, "complete_structural_edges": True,
                        "exact_rh": name in evidence.ROOTS[-2:], "type": "RiemannHypothesis"})
                (directory / "smoke.log").write_text("COMPACT_WINDOW_AUDIT_CONTROLS_PASS\n")
            if role == "independent":
                (directory / "fresh-kernel.log").write_text("COMPACT_FRESH_KERNEL_PASS\n" * 2)
            if role in evidence.ALTERNATE_ROUTES:
                route = evidence.ALTERNATE_ROUTES[role]
                (directory / "checker/checker-preflight-pass.txt").write_text("NATIVE_CHECKER_PREFLIGHT_PASS\n")
                (directory / "commands.log").write_text(f"lake comparator --config compact_comparator/{route}.json \n")
                (directory / f"{route}-comparator.log").write_text(
                    "Running nanoda kernel on solution\nYour solution is okay!\n")
            with patch.dict(os.environ, environment):
                evidence.receipt(role, directory)
        return environment, paths

    def test_two_alternate_receipts_required_for_acceptance(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            environment, _ = self.complete_matrix_fixture(root)
            output = root / "review.json"
            with patch.dict(os.environ, environment), redirect_stdout(io.StringIO()):
                evidence.compare(root, output)
            packet = evidence.read(output)
            self.assertEqual(set(packet["jobs"]), set(evidence.ROLES))
            self.assertEqual(set(evidence.ALTERNATE_ROUTES),
                             {"alternate-windows", "alternate-displacement"})
            self.assertEqual(packet["formal_validation"], "PASS")

    def test_missing_swapped_or_wrong_alternate_receipts_rejected(self):
        for mutation in ("missing", "swapped", "missing-log", "wrong-invocation"):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                environment, paths = self.complete_matrix_fixture(root)
                windows = paths["alternate-windows"]
                displacement = paths["alternate-displacement"]
                if mutation == "missing":
                    (displacement / "job.json").unlink()
                elif mutation == "swapped":
                    first, second = (windows / "job.json").read_bytes(), (displacement / "job.json").read_bytes()
                    (windows / "job.json").write_bytes(second)
                    (displacement / "job.json").write_bytes(first)
                else:
                    if mutation == "missing-log":
                        (displacement / "displacement-comparator.log").unlink()
                    else:
                        (displacement / "commands.log").write_text(
                            "lake comparator --config compact_comparator/windows.json\n")
                    job = evidence.read(displacement / "job.json")
                    job["files"] = evidence.files(displacement)
                    evidence.write(displacement / "job.json", job)
                with patch.dict(os.environ, environment), self.assertRaises(ValueError):
                    evidence.compare(root, root / "review.json")

    def test_stale_alternate_receipts_rejected(self):
        for role in ("alternate-windows", "alternate-displacement"):
            for field in ("head", "tree", "run", "attempt"):
                with self.subTest(role=role, field=field), tempfile.TemporaryDirectory() as temp:
                    root = Path(temp)
                    environment, paths = self.complete_matrix_fixture(root)
                    path = paths[role] / "job.json"
                    job = evidence.read(path)
                    job[field] = "stale"
                    evidence.write(path, job)
                    with patch.dict(os.environ, environment), self.assertRaises(ValueError):
                        evidence.compare(root, root / "review.json")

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
