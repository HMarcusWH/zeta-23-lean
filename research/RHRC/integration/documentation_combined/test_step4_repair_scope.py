"""Negative controls for the exact qualification-repair source transition."""

import copy
from hashlib import sha256
import unittest

from . import step4_repair_scope as scope


def row(n):
    return ("100644", "blob", f"{n:040x}")


class RepairSourceControls(unittest.TestCase):
    def setUp(self):
        self.before = {scope.DISPATCHER: row(1), "candidate.lean": row(2),
                       "frozen.lean": row(3), "mutable.json": row(4), "protected.json": row(5)}
        self.authored = {**self.before, scope.DISPATCHER: row(6),
                         "candidate.lean": row(7), scope.SELF: row(8), "tests.py": row(9)}
        self.review = {
            "added": {p: list(self.authored[p]) for p in (scope.SELF, "tests.py")},
            "edited": {p: {"before": list(self.before[p]), "after": list(self.authored[p])}
                       for p in (scope.DISPATCHER, "candidate.lean")},
            "file_classes": {scope.SELF: "RESEARCH_EXECUTABLE", "tests.py": "RESEARCH_EXECUTABLE"},
            "standalone_module_roles": {},
        }
        self.template = b"# reviewed validator\n" + scope.pin(scope.UNSEALED)
        self.digest = sha256(b"reviewed policy").hexdigest()

    def check_review(self, authored=None, review=None):
        return scope.review_delta(self.before, authored or self.authored, {"frozen.lean"},
                                  {"mutable.json", "protected.json"}, review or self.review,
                                  {"RESEARCH_EXECUTABLE", "LEAN_SOURCE"})

    def test_exact_review_passes(self):
        self.assertEqual(self.check_review(), self.review)

    def test_declared_but_unreviewed_bytes_and_paths_reject(self):
        for path in ("candidate.lean", "tests.py", scope.SELF):
            with self.subTest(path=path):
                authored = {**self.authored, path: row(100)}
                with self.assertRaises(ValueError):
                    self.check_review(authored)
        with self.assertRaises(ValueError):
            self.check_review({**self.authored, "extra.py": row(100)})

    def test_even_reviewed_frozen_or_generated_changes_reject(self):
        for path in ("frozen.lean", "mutable.json", "protected.json"):
            with self.subTest(path=path):
                authored = {**self.authored, path: row(100)}
                review = copy.deepcopy(self.review)
                review["edited"][path] = {"before": list(self.before[path]), "after": list(row(100))}
                with self.assertRaises(ValueError):
                    self.check_review(authored, review)

    def test_deletion_and_premature_seal_reject(self):
        authored = dict(self.authored)
        del authored["frozen.lean"]
        with self.assertRaises(ValueError):
            self.check_review(authored)
        with self.assertRaises(ValueError):
            self.check_review({**self.authored, scope.POLICY: row(100)})

    def test_bad_classification_or_undeclared_role_reject(self):
        for mutation in (lambda r: r["file_classes"].pop("tests.py"),
                         lambda r: r["file_classes"].update({"tests.py": "UNKNOWN"}),
                         lambda r: r["standalone_module_roles"].update({"Unreviewed": scope.ROLE})):
            review = copy.deepcopy(self.review)
            mutation(review)
            with self.assertRaises(ValueError):
                self.check_review(review=review)

    def test_reviewed_symlink_still_rejects(self):
        authored = {**self.authored, "tests.py": ("120000", "blob", "a" * 40)}
        review = copy.deepcopy(self.review)
        review["added"]["tests.py"] = list(authored["tests.py"])
        with self.assertRaises(ValueError):
            self.check_review(authored, review)

    def sealed(self):
        return {**self.authored, scope.SELF: row(10), scope.POLICY: row(11)}

    def check_seal(self, current, validator=None, digest=None):
        installed = self.template.replace(scope.pin(scope.UNSEALED), scope.pin(self.digest))
        return scope.check_sealed(self.authored, current, {"mutable.json"}, self.template,
                                  lambda p: installed if validator is None else validator,
                                  self.digest if digest is None else digest)

    def test_only_reviewed_generated_successors_pass(self):
        self.assertEqual(self.check_seal(self.sealed()), set())
        self.assertEqual(self.check_seal({**self.sealed(), "mutable.json": row(100)}), {"mutable.json"})
        for path in ("protected.json", "candidate.lean", "tests.py", scope.DISPATCHER):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.check_seal({**self.sealed(), path: row(100)})

    def test_missing_policy_extra_paths_and_mutated_template_reject(self):
        current = self.sealed()
        del current[scope.POLICY]
        with self.assertRaises(ValueError):
            self.check_seal(current)
        with self.assertRaises(ValueError):
            self.check_seal({**self.sealed(), "injected.py": row(100)})
        with self.assertRaises(ValueError):
            self.check_seal(self.sealed(), validator=b"changed validator")
        with self.assertRaises(ValueError):
            self.check_seal(self.sealed(), digest=scope.UNSEALED)

    def test_dispatcher_requires_exact_predecessor_and_cannot_repeat_transition(self):
        before = b'    r3_anchor = "fcb5e2c969438028371679b9f441eeba872383f3"\n'
        after = scope.dispatcher_postimage(before)
        self.assertIn(b"head != repair_base and composition_ancestor(repair_base)", after)
        with self.assertRaises(ValueError):
            scope.dispatcher_postimage(b"unknown source dispatcher")
        with self.assertRaises(ValueError):
            scope.dispatcher_postimage(before + before)
        with self.assertRaises(ValueError):
            scope.dispatcher_postimage(after)


if __name__ == "__main__":
    unittest.main()
