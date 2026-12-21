"""Controls for exact reviewed intake repairs and unchanged frozen inputs."""

import copy
from hashlib import sha256
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import replay_intake_transition as transition
import replay_execution as replay


FROZEN_REPLAY_SHA256 = "b09c4897378f6356e8f013f273baa78919b3a9b4e6833a2754580536b82715ab"
INTAKE_RUNNER_COMMIT = "6ac0d1b41d77f40bc446dd6c17273e24cb218457"
# f8d126b9 isolates shared provider transitions when staging a subset of its files.
SHARED_RUNNER_SHA256 = "10b19f42b9c2a3065f06e31fb5f8e77ed11025d5720ed14f4b1cb07561f59f4e"
SHARED_RUNNER_COMMIT = "279598484d0934b70af7d85bdbecb607520e25d7"
DIAGNOSTIC_RUNNER_SHA256 = "f6e283ad6d1de60fb7ba30dc9201bcbf33251dfacd0a351df24ac6e5b71b07a0"
REPAIR_IMPORT = (b"from replay_intake_transition import SOURCES as REPAIRED_INTAKE_SOURCES, "
                 b"authenticate as authenticate_repaired_intake\n")
REPAIR_BRANCH = (b"    if source in REPAIRED_INTAKE_SOURCES:\n"
                 b"        return authenticate_repaired_intake(REPO, head, source, frozen_blob, owner)\n")


def authenticate_execution_payload(original, successor):
    """The first intake runner differs only at the two reviewed extension sites."""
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


def authenticate_shared_runner(payload):
    if sha256(payload).hexdigest() != SHARED_RUNNER_SHA256:
        raise ValueError("Shared provider runner differs from the reviewed repair")


def authenticate_diagnostic_runner(shared, payload):
    """Pin both versions and reconstruct the exact predecessor outside failure reporting."""
    authenticate_shared_runner(shared)
    if sha256(payload).hexdigest() != DIAGNOSTIC_RUNNER_SHA256:
        raise ValueError("Diagnostic runner differs from the reviewed repair")
    start = payload.index(b"LEAN_ERROR = re.compile(")
    stop = payload.index(b"def main():", start)
    old = b'print("FAILED", name, path.read_text(encoding="utf-8", errors="replace")[-6000:], flush=True)'
    new = (b'print("FAILED", name, flush=True)\n'
           b'            print(failure_excerpt(path.read_text(encoding="utf-8", errors="replace")), flush=True)')
    if payload.count(new) != 1 or (payload[:start] + payload[stop:]).replace(new, old) != shared:
        raise ValueError("Diagnostic change affected the execution path")


class ReplayIntakeTransitionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repo = Path(__file__).resolve().parents[2]
        runner = "verification/step4-pr333/replay_execution.py"
        cls.intake_runner = transition.git(cls.repo, "show", INTAKE_RUNNER_COMMIT + ":" + runner)
        cls.shared_runner = transition.git(cls.repo, "show", SHARED_RUNNER_COMMIT + ":" + runner)
        cls.active_runner = (cls.repo / runner).read_bytes()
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
        successor = self.intake_runner
        self.assertEqual(original, transition.git(self.repo, "show",
            transition.BASE + ":verification/step4-pr333/replay_successor.py"))
        authenticate_execution_payload(original, successor)
        self.assertNotIn(b"replay_successor.py", successor)

    def test_execution_successor_unrelated_changes_and_missing_branch_reject(self):
        policy = self.repo / "verification/step4-pr333"
        original = (policy / "replay_successor.py").read_bytes()
        successor = self.intake_runner
        for altered in (successor + b"\n", successor.replace(REPAIR_IMPORT, b""),
                        successor.replace(REPAIR_BRANCH, b""),
                        successor.replace(b"provisionally.", b"accepted.")):
            with self.subTest(payload=sha256(altered).hexdigest()), self.assertRaises(ValueError):
                authenticate_execution_payload(original, altered)
        with self.assertRaises(ValueError):
            authenticate_execution_payload(original + b"\n", successor)

    def test_shared_provider_runner_is_exact(self):
        authenticate_shared_runner(self.shared_runner)
        authenticate_diagnostic_runner(self.shared_runner, self.active_runner)

    def test_diagnostic_runner_rejects_rollback_and_mutations(self):
        for altered in (self.shared_runner, self.intake_runner, self.active_runner + b"\n",
                        self.active_runner.replace(REPAIR_BRANCH, b""),
                        self.active_runner.replace(b"return run.returncode == 0", b"return True"),
                        self.active_runner.replace(b"provider_transitions = {}", b"provider_transitions = source_transitions")):
            self.assertNotEqual(altered, self.active_runner)
            with self.assertRaises(ValueError):
                authenticate_diagnostic_runner(self.shared_runner, altered)

    def test_shared_provider_runner_rejects_rollback_and_mutations(self):
        active = self.shared_runner
        for altered in (self.intake_runner, active + b"\n", active.replace(REPAIR_BRANCH, b""),
                        active.replace(b"provider_transitions = {}", b"provider_transitions = source_transitions"),
                        active.replace(b"authenticate_research_intake(head, provider, provider_transitions)", b"pass")):
            self.assertNotEqual(altered, active)
            with self.subTest(payload=sha256(altered).hexdigest()), self.assertRaises(ValueError):
                authenticate_shared_runner(altered)

    def test_failed_provider_cannot_stage_partial_transitions(self):
        def reject(head, provider, records):
            records[transition.PREFIX + "M53EmptyCompletion.lean"] = {"effective_blob": "unverified"}
            raise ValueError("provider rejected")

        staged = {}
        with patch.object(replay, "authenticate_research_intake", reject):
            with self.assertRaisesRegex(ValueError, "provider rejected"):
                replay.authenticate_shared_sources("head", "continuation-m54-sharp-handoff", staged)
        self.assertEqual(staged, {})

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
