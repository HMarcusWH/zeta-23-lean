"""Controls for preserved archived pins and explicit current donor transitions."""

import copy
import json
from pathlib import Path
import unittest

import retained_donor_transition as transition


class DonorTransitionTests(unittest.TestCase):
    def setUp(self):
        self.repo = Path(__file__).resolve().parents[3]
        raw = transition.git(self.repo, "show", transition.BASE + ":" + transition.WORKFLOW)
        self.rows = transition.original_rows(raw)
        self.manifest = json.loads(transition.MANIFEST.read_bytes())
        changed = {r["path"]: r for r in self.manifest["transitions"]}
        self.blobs = {}
        for old, active, path in self.rows:
            record = changed.get(path, {"baseline_blob": active, "current_blob": active})
            self.blobs[transition.ARCHIVED, path] = old
            self.blobs[transition.BASE, path] = record["baseline_blob"]
            self.blobs["HEAD", path] = record["current_blob"]

    def check(self, rows=None, manifest=None):
        return transition.checked_rows(self.rows if rows is None else rows, self.rows,
            self.manifest if manifest is None else manifest,
            lambda ref, path: self.blobs[ref, path])

    def test_exact_five_transitions_preserve_all_34_rows(self):
        self.assertEqual(len(self.check()), 34)

    def test_changed_omitted_duplicate_and_reordered_rows_reject(self):
        altered = list(self.rows)
        altered[0] = ("0" * 40, *altered[0][1:])
        for bad in (altered, self.rows[1:], self.rows + [self.rows[0]], list(reversed(self.rows))):
            with self.subTest(rows=len(bad)), self.assertRaises(ValueError):
                self.check(rows=bad)

    def test_archived_predecessor_and_current_drift_reject(self):
        path = self.manifest["transitions"][0]["path"]
        for ref in (transition.ARCHIVED, transition.BASE, "HEAD"):
            with self.subTest(ref=ref):
                old = self.blobs[ref, path]
                self.blobs[ref, path] = "0" * 40
                with self.assertRaises(ValueError):
                    self.check()
                self.blobs[ref, path] = old

    def test_nontransition_source_cannot_drift(self):
        path = self.rows[0][2]
        self.blobs["HEAD", path] = "0" * 40
        with self.assertRaises(ValueError):
            self.check()

    def test_extra_missing_or_misbound_transition_reject(self):
        for field in ("path", "archived_blob", "legacy_active_pin", "baseline_blob", "current_blob"):
            bad = copy.deepcopy(self.manifest)
            bad["transitions"][0][field] = "0" * 40
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check(manifest=bad)
        for count in (4, 6):
            bad = copy.deepcopy(self.manifest)
            bad["transitions"] = (bad["transitions"] + [bad["transitions"][0]])[:count]
            with self.subTest(count=count), self.assertRaises(ValueError):
                self.check(manifest=bad)

    def test_acceptance_or_baseline_promotion_reject(self):
        for key, value in (("proof_acceptance", True), ("baseline", "0" * 40),
                           ("legacy_row_count", 33), ("schema", "unknown")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(manifest={**self.manifest, key: value})


if __name__ == "__main__":
    unittest.main()
