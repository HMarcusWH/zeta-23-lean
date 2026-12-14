"""Run with python3 -B .github/scripts/test_build_jobs.py from the repository root."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import build_telemetry as timing
from check_step4_pairs import reconcile


class BuildJobs(unittest.TestCase):
    def test_batch_keeps_every_result(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            lake, report = root / "lake", root / "targets"
            lake.write_text('#!/bin/bash\necho "$*" >> "$CALLS"\n[[ "$*" != *second* ]]\n')
            lake.chmod(0o755)
            calls = root / "calls"
            env = dict(os.environ, PATH=work+":"+os.environ["PATH"], CALLS=str(calls))
            def run(*names):
                return subprocess.run(["bash", ".github/scripts/lake_batch.sh", report, *names],
                                      env=env, capture_output=True).returncode
            self.assertEqual(run("first", "third"), 0)
            self.assertEqual(calls.read_text().splitlines(), ["build first third"])
            self.assertNotEqual(run("first", "second", "third"), 0)
            self.assertEqual(report.read_text().splitlines(), ["first PASS", "second FAIL", "third PASS"])
            self.assertNotEqual(run(), 0)

    def test_pairs_fail_closed(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            def run(scopes=("mandatory",), attempt="1"):
                return reconcile(root, {"native": list(scopes)}, "head", "tree", "11", attempt)
            with self.assertRaises(ValueError):
                run()
            folder = root / "integrated-native-full-mandatory-11-1"
            folder.mkdir()
            path = folder / "native-full-gate.json"
            record = {"schema": "PR333_NATIVE_FULL_SCOPE_V2_REPEAT", "scope": "mandatory",
                      "head": "head", "tree": "tree", "proof_acceptance": False,
                      "qualification": "PASS_SCOPED_SUPPORT_GATES_NO_PROJECT_ADMISSION",
                      "partition_schema": "PR333_NATIVE_MANDATORY_PARTITION_JOIN_V1", "partition_count": 8,
                      "partition_receipt_sha256": {f"mandatory-part-{i}": "a" * 64 for i in range(8)},
                      "root_denominator": 48, "unit_denominator": 46,
                      "roots": [{"root": f"root{i}", "unit_id": f"unit{i % 46}"} for i in range(48)]}
            path.write_text(json.dumps(record))
            self.assertEqual(run(), 1)
            with self.assertRaises(ValueError):
                run(("mandatory", "mandatory"))
            with self.assertRaises(ValueError):
                run(attempt="2")
            for key, value in (("scope", "other"), ("head", "wrong"), ("tree", "wrong"),
                               ("proof_acceptance", True), ("qualification", "FAIL"),
                               ("schema", "PR333_NATIVE_FULL_SCOPE_V1_REPEAT"),
                               ("partition_count", 7), ("partition_receipt_sha256", {}),
                               ("root_denominator", 47), ("unit_denominator", 45), ("roots", [])):
                path.write_text(json.dumps(record | {key: value}))
                with self.assertRaises(ValueError):
                    run()

    def test_replay_reordering_preserves_all_entries(self):
        text = Path(".github/workflows/step4-pr333-orchestrate.yml").read_text()
        entries = re.compile(r"- epoch: (\S+)\s+scope: (\S+)\s+purpose: (\S+)")
        rows = [dict(name="Replay " + " / ".join(entry), workflow=".github/workflows/step4-pr333-orchestrate.yml",
                     elapsed_seconds=n, conclusion="success") for n, entry in enumerate(entries.findall(text), 1)]
        self.assertEqual(len(rows), 99)
        reordered = timing.order(text, rows)
        self.assertEqual(entries.findall(reordered), entries.findall(text)[::-1])
        rows[-1]["conclusion"] = "cancelled"
        with self.assertRaises(ValueError):
            timing.order(text, rows)


if __name__ == "__main__":
    unittest.main()
