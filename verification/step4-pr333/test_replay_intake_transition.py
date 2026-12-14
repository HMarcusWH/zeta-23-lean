"""Controls for exact reviewed intake repairs and unchanged frozen inputs."""

import copy
from hashlib import sha256
import json
from pathlib import Path
import unittest

import replay_intake_transition as transition
import replay_execution as replay


FROZEN_REPLAY_SHA256 = "b09c4897378f6356e8f013f273baa78919b3a9b4e6833a2754580536b82715ab"
REPAIR_IMPORT = (b"from replay_intake_transition import SOURCES as REPAIRED_INTAKE_SOURCES, "
                 b"authenticate as authenticate_repaired_intake\n")
REPAIR_BRANCH = (b"    if source in REPAIRED_INTAKE_SOURCES:\n"
                 b"        return authenticate_repaired_intake(REPO, head, source, frozen_blob, owner)\n")


def authenticate_execution_payload(original, successor):
    """The active runner differs only at the two reviewed extension sites."""
    if sha256(original).hexdigest() != FROZEN_REPLAY_SHA256:
        raise ValueError("Frozen replay helper changed")
    import_site = b"from m37_policy import check_lexical\n"
    branch_site = (b"def authenticate_intake_source(head, source, frozen_blob, owner):\n"
                   b"    active_blob = revision(f\"{head}:{source}\")\n")
    if original.count(import_site) != 1 or original.count(branch_site) != 1:
        raise ValueError("Reviewed runner extension site changed")
    expected = original.replace(import_site, import_site + REPAIR_IMPORT).replace(
        branch_site, branch_site + REPAIR_BRANCH)
    if successor != expected:
        raise ValueError("Execution runner differs beyond its reviewed source-authentication branch")


class ReplayIntakeTransitionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repo = Path(__file__).resolve().parents[2]
        cls.rows = transition.manifest()
        cls.views = {}
        for path, row in cls.rows.items():
            after = transition.git(cls.repo, "show", transition.REPAIR + ":" + path)
            cls.views[path] = {
                "active_blob": row["repaired_blob"], "baseline_blob": row["frozen_blob"],
                "repair_blob": row["repaired_blob"], "base_ancestor": True, "repair_ancestor": True,
                "baseline_tree": transition.BASE_TREE, "repair_tree": transition.REPAIR_TREE,
                "repair_parents": [transition.BASE],
                "before": transition.git(cls.repo, "show", transition.BASE + ":" + path),
                "after": after, "current": after,
            }

    def check(self, path, *, row=None, owner=None, frozen=None, view=None):
        expected = self.rows[path]
        return transition.checked_transition(expected if row is None else row,
            expected["owner"] if owner is None else owner,
            expected["frozen_blob"] if frozen is None else frozen,
            self.views[path] if view is None else view)

    def test_execution_successor_preserves_exact_original_runner(self):
        policy = self.repo / "verification/step4-pr333"
        original = (policy / "replay_successor.py").read_bytes()
        successor = (policy / "replay_execution.py").read_bytes()
        self.assertEqual(original, transition.git(self.repo, "show",
            transition.BASE + ":verification/step4-pr333/replay_successor.py"))
        authenticate_execution_payload(original, successor)
        self.assertNotIn(b"replay_successor.py", successor)

    def test_execution_successor_unrelated_changes_and_missing_branch_reject(self):
        policy = self.repo / "verification/step4-pr333"
        original = (policy / "replay_successor.py").read_bytes()
        successor = (policy / "replay_execution.py").read_bytes()
        for altered in (successor + b"\n", successor.replace(REPAIR_IMPORT, b""),
                        successor.replace(REPAIR_BRANCH, b""),
                        successor.replace(b"provisionally.", b"accepted.")):
            with self.subTest(payload=sha256(altered).hexdigest()), self.assertRaises(ValueError):
                authenticate_execution_payload(original, altered)
        with self.assertRaises(ValueError):
            authenticate_execution_payload(original + b"\n", successor)

    def test_exact_four_repairs_preserve_ten_public_headers(self):
        records = [self.check(path) for path in self.rows]
        self.assertEqual(len(records), 4)
        self.assertEqual(sum(row["declaration_count"] for row in records), 10)
        self.assertTrue(all(row["proof_acceptance"] is False and row["scientific_admission"] is False
                            for row in records))

    def test_actual_committed_repair_and_original_head_authentication(self):
        for path, row in self.rows.items():
            with self.subTest(path=path):
                self.assertEqual(replay.RESEARCH_INTAKES[row["scope"]]["source_blobs"][path], row["frozen_blob"])
                self.assertIsNone(replay.authenticate_intake_source(
                    transition.BASE, path, row["frozen_blob"], row["owner"]))
                actual = replay.authenticate_intake_source(
                    transition.REPAIR, path, row["frozen_blob"], row["owner"])
                self.assertEqual(actual, self.check(path))

    def test_owner_original_pin_and_unregistered_source_reject(self):
        path = next(iter(self.rows))
        for kwargs in ({"owner": "OTHER"}, {"frozen": "0" * 40},
                       {"row": {**self.rows[path], "path": "Unregistered.lean"}}):
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                self.check(path, **kwargs)

    def test_old_source_is_valid_only_before_repair_ancestry(self):
        for path, row in self.rows.items():
            old = {**self.views[path], "active_blob": row["frozen_blob"], "repair_ancestor": False}
            self.assertIsNone(self.check(path, view=old))
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.check(path, view={**old, "repair_ancestor": True})

    def test_missing_ancestry_wrong_parent_and_tree_reject(self):
        path = next(iter(self.rows))
        changes = {"base_ancestor": False, "repair_ancestor": False,
                   "repair_parents": [transition.BASE, "0" * 40],
                   "baseline_tree": "0" * 40, "repair_tree": "0" * 40}
        for key, value in changes.items():
            with self.subTest(field=key), self.assertRaises(ValueError):
                self.check(path, view={**self.views[path], key: value})

    def test_preimage_postimage_and_working_payload_drift_reject(self):
        path = next(iter(self.rows))
        for key in ("baseline_blob", "repair_blob", "active_blob"):
            with self.subTest(field=key), self.assertRaises(ValueError):
                self.check(path, view={**self.views[path], key: "0" * 40})
        for key in ("before", "after", "current"):
            with self.subTest(field=key), self.assertRaises(ValueError):
                self.check(path, view={**self.views[path], key: self.views[path][key] + b"\n"})

    def test_declaration_change_rejects_even_with_updated_payload_digest(self):
        path = next(iter(self.rows))
        changed = self.views[path]["after"].replace(b"theorem ", b"theorem altered_", 1)
        row = {**self.rows[path], "after_sha256": sha256(changed).hexdigest()}
        with self.assertRaises(ValueError):
            self.check(path, row=row, view={**self.views[path], "after": changed, "current": changed})

    def test_manifest_changes_and_acceptance_promotion_reject(self):
        original = json.loads(transition.MANIFEST.read_bytes())
        shortened = copy.deepcopy(original)
        shortened["transitions"].pop()
        for bad in (shortened, {**original, "proof_acceptance": True},
                    {**original, "repair": "0" * 40}):
            with self.assertRaises(ValueError):
                transition.manifest((json.dumps(bad, indent=2, sort_keys=True) + "\n").encode())


if __name__ == "__main__":
    unittest.main()
