"""Rejection controls for source composition; no mathematical acceptance."""
import copy
import hashlib
import json
from pathlib import Path
import unittest

import check_composition as c


class CompositionControls(unittest.TestCase):
    def setUp(self):
        self.m = json.loads((Path(__file__).parent / "INPUTS.json").read_text())

    def test_exact_manifest(self):
        c.validate_manifest(self.m)

    def test_evidence_keeps_exact_donor_sources(self):
        evidence = json.loads((Path(__file__).parent / "EVIDENCE_SOURCES.json").read_text())
        c.validate_evidence(evidence, self.m)
        evidence["lanes"][0]["source_commit"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "donor identities"):
            c.validate_evidence(evidence, self.m)

    def test_donor_evidence_cannot_transfer_acceptance(self):
        evidence = json.loads((Path(__file__).parent / "EVIDENCE_SOURCES.json").read_text())
        evidence["lanes"][0]["proof_acceptance_transferred"] = True
        with self.assertRaisesRegex(ValueError, "cannot promote"):
            c.validate_evidence(evidence, self.m)

    def test_missing_lane_rejected(self):
        self.m["donors"].pop()
        with self.assertRaisesRegex(ValueError, "eight exact"):
            c.validate_manifest(self.m)

    def test_duplicate_path_rejected(self):
        self.m["paths"][-1] = copy.deepcopy(self.m["paths"][0])
        with self.assertRaisesRegex(ValueError, "distinct donor"):
            c.validate_manifest(self.m)

    def test_changed_mathematical_postimage_rejected(self):
        self.m["paths"][0]["accepted_blob"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "reconciliation"):
            c.validate_manifest(self.m)

    def test_omitted_final_metadata_rejected(self):
        row = next(r for r in self.m["paths"] if r["path"] == c.METADATA_PATH)
        row["accepted_blob"] = row["donor_blob"]
        with self.assertRaisesRegex(ValueError, "reconciliation"):
            c.validate_manifest(self.m)

    def test_source_pass_cannot_promote(self):
        for field in ("proof_acceptance", "independent_supplier_admitted", "admission_changed"):
            m = copy.deepcopy(self.m)
            m[field] = True
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "cannot promote"):
                c.validate_manifest(m)

    def test_unlisted_framework_edit_rejected(self):
        self.m["integration_edited_paths"].append("lean-toolchain")
        with self.assertRaisesRegex(ValueError, "framework edits"):
            c.validate_manifest(self.m)

    def test_duplicate_framework_entry_rejected(self):
        self.m["integration_edited_paths"].append(self.m["integration_edited_paths"][0])
        with self.assertRaisesRegex(ValueError, "framework edits"):
            c.validate_manifest(self.m)

    def test_postimage_binds_bytes_and_size(self):
        raw = b"example : True := True.intro\n"
        row = {"path": "test.lean", "accepted_blob": c.blob(raw),
               "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
        c.validate_postimage(row, raw)
        with self.assertRaisesRegex(ValueError, "postimage differs"):
            c.validate_postimage(row, raw + b" ")
        row["bytes"] += 1
        with self.assertRaisesRegex(ValueError, "postimage differs"):
            c.validate_postimage(row, raw)

    def delta_fixture(self):
        old = ("100644", "blob", "1" * 40)
        new = ("100644", "blob", "2" * 40)
        before = {p: old for p in self.m["integration_edited_paths"]}
        before["protected.lean"] = old
        current = {p: new for p in self.m["integration_edited_paths"]}
        current["protected.lean"] = old
        for path, (prior, repaired) in c.SUCCESSOR_REPAIR_PAIRS.items():
            before[path] = ("100644", "blob", prior)
            current[path] = ("100644", "blob", repaired)
        for p in [r["path"] for r in self.m["paths"]] + self.m["integration_added_paths"]:
            current[p] = new
        return before, current

    def test_exact_delta(self):
        c.validate_delta(self.m, *self.delta_fixture())

    def test_exact_successor_repair_rejects_reversion_and_substitution(self):
        for path in c.SUCCESSOR_REPAIR_PAIRS:
            before, current = self.delta_fixture()
            current[path] = ("100644", "blob", "3" * 40)
            with self.assertRaisesRegex(ValueError, "successor repair blob"):
                c.validate_delta(self.m, before, current)
            current[path] = before[path]
            with self.assertRaisesRegex(ValueError, "existing-source edit"):
                c.validate_delta(self.m, before, current)

    def test_prior_source_mutation_rejected(self):
        before, current = self.delta_fixture()
        current["protected.lean"] = ("100644", "blob", "3" * 40)
        with self.assertRaisesRegex(ValueError, "existing-source edit"):
            c.validate_delta(self.m, before, current)

    def test_unlisted_addition_and_deletion_rejected(self):
        before, current = self.delta_fixture()
        current["nearby-unreviewed.lean"] = ("100644", "blob", "3" * 40)
        with self.assertRaisesRegex(ValueError, "addition inventory"):
            c.validate_delta(self.m, before, current)
        before, current = self.delta_fixture()
        del current["protected.lean"]
        with self.assertRaisesRegex(ValueError, "deleted"):
            c.validate_delta(self.m, before, current)

    def test_symlink_rejected(self):
        before, current = self.delta_fixture()
        current[self.m["paths"][0]["path"]] = ("120000", "blob", "4" * 40)
        with self.assertRaisesRegex(ValueError, "nonregular"):
            c.validate_delta(self.m, before, current)


if __name__ == "__main__":
    unittest.main()
