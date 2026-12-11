"""Rejection tests for the finite source continuation and seal."""

import unittest

from . import step4_r3_scope as scope


OLD = ("100644", "blob", "1" * 40)
NEW = ("100644", "blob", "2" * 40)
PROOF = "Zeta23/Step4Compression/R3Example.lean"
FIXTURE = "verification/step4-pr333/expected/OldExpected.lean"
RUNNER = "verification/step4-pr333/r3-integration-20261210/supplemental.py"
PRODUCT = "research/RHRC/graph/current.json"


class ReviewedSuccessorTest(unittest.TestCase):
    def setUp(self):
        self.anchor = {scope.DISPATCHER: OLD, RUNNER: OLD, FIXTURE: OLD, PRODUCT: OLD}
        self.authored = {**self.anchor, scope.DISPATCHER: NEW, RUNNER: NEW, scope.SELF: NEW, PROOF: NEW}
        elementary = scope.delta(self.anchor, self.authored)
        self.review = {
            "added": elementary["added"],
            "edited": {p: {"before": list(self.anchor[p]), "after": after}
                       for p, after in elementary["edited"].items()},
            "file_classes": {scope.SELF: "RESEARCH_EXECUTABLE", PROOF: "LEAN_SOURCE"},
            "standalone_module_roles": {"Zeta23.Step4Compression.R3Example": scope.ROLE},
        }

    def check_review(self):
        return scope.reviewed_source(self.anchor, self.authored, {FIXTURE}, {PRODUCT}, self.review,
                                     {"RESEARCH_EXECUTABLE", "LEAN_SOURCE"})

    def test_exact_runner_edit_with_preserved_fixture(self):
        self.assertEqual(self.check_review(), self.review)

    def test_preimage_and_frozen_fixture_rejection(self):
        self.review["edited"][RUNNER]["before"] = list(NEW)
        with self.assertRaisesRegex(ValueError, "exact path/blob"):
            self.check_review()
        self.review["edited"][RUNNER]["before"] = list(OLD)
        self.authored[FIXTURE] = NEW
        self.review["edited"][FIXTURE] = {"before": list(OLD), "after": list(NEW)}
        with self.assertRaisesRegex(ValueError, "original fixtures"):
            self.check_review()

    def test_seal_needs_policy_and_preserves_reviewed_bytes(self):
        digest = "d" * 64
        template = scope.pin(scope.UNSEALED)
        sealed = {**self.authored, scope.POLICY: NEW, PRODUCT: NEW}
        read = lambda _path: scope.pin(digest)
        self.assertEqual(scope.classify_sealed(self.authored, sealed, {PRODUCT}, set(),
                                              read, template, digest), {PRODUCT})
        with self.assertRaisesRegex(ValueError, "protected canonical product"):
            scope.classify_sealed(self.authored, sealed, {PRODUCT}, {PRODUCT}, read, template, digest)
        with self.assertRaisesRegex(ValueError, "reviewed authored inventory"):
            scope.classify_sealed(self.authored, self.authored, {PRODUCT}, set(), read, template, digest)
        sealed[RUNNER] = OLD
        with self.assertRaisesRegex(ValueError, "reviewed source"):
            scope.classify_sealed(self.authored, sealed, {PRODUCT}, set(), read, template, digest)


if __name__ == "__main__":
    unittest.main()
