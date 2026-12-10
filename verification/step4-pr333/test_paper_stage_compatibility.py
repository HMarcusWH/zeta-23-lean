#!/usr/bin/env python3
"""Exercise the successor link without acquiring packages or invoking Lean."""

import json
from pathlib import Path
import tempfile
import unittest

import paper_stage_compatibility as paper


class PaperCompatibility(unittest.TestCase):
    def test_exact_predecessor_and_effective_identification(self):
        helper = paper.load("apply")
        manifest_bytes, manifest = helper.manifest_bytes()
        identity = {"head": "1" * 40, "tree": "2" * 40}
        row = manifest["rows"][0]
        original = {**identity, "sources": {helper.PATH: row["before_sha256"], "other": "untouched"}}
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp)
            predecessor = stage / "s3-source.json"
            copied = stage / "source-before.json"
            effective = stage / "source-effective.json"
            original_bytes = json.dumps(original).encode()
            predecessor.write_bytes(original_bytes)
            copied.write_bytes(original_bytes)
            result = {
                **original, "sources": {**original["sources"], helper.PATH: row["after_sha256"]},
                "integration_compatibility": {
                    "schema": "STEP4_ANALYTIC_STAGE_COMPATIBILITY_LINK_V1",
                    "manifest_sha256": helper.digest(manifest_bytes),
                    "predecessor_receipt": str(copied),
                    "predecessor_receipt_sha256": helper.digest(original_bytes),
                    "path": helper.PATH, "before_git_blob": helper.BEFORE,
                    "after_git_blob": helper.AFTER, "proof_acceptance": False,
                },
            }
            effective.write_text(json.dumps(result), encoding="utf-8")
            verified, binding = paper.exercise(predecessor, effective, identity)
            self.assertEqual(verified, result)
            self.assertEqual(binding["predecessor_receipt_sha256"], helper.digest(original_bytes))
            self.assertEqual(binding["effective_receipt_sha256"], helper.digest(effective.read_bytes()))

            with self.assertRaisesRegex(ValueError, "different source tree"):
                paper.exercise(predecessor, effective, {**identity, "tree": "3" * 40})
            predecessor.write_bytes(original_bytes + b"\n")
            with self.assertRaisesRegex(ValueError, "does not descend"):
                paper.exercise(predecessor, effective, identity)
            predecessor.write_bytes(original_bytes)
            result["sources"]["other"] = "modified"
            effective.write_text(json.dumps(result), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "unreviewed"):
                paper.exercise(predecessor, effective, identity)


if __name__ == "__main__":
    unittest.main()
