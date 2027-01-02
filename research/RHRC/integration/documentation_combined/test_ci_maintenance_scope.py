"""Keep the already published proof and the CI-only follow-up separate."""
from hashlib import sha256
import unittest

from . import ci_maintenance_scope as scope
from .step4_native_continuation_scope import classification_rules, classify, git

REPO = scope.integrated.combined.REPO
A, S, G, M = (c * 40 for c in "1234")
PROOF = "research/NativeTensorStep4/NativeTensor/Finish.lean"
SHARD = min(scope.integrated.REGISTERED_SHARDS)
TEMPLATE = b'AUTHORED = "' + b'0' * 40 + b'"'


class MaintenanceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = {p: git(REPO, "show", scope.BASE + ":" + p)
                   for p in scope.GUIDES | {scope.GRAPH}}
        cls.data = {p: (REPO / p).read_bytes() for p in cls.old.keys() | scope.RECEIPTS.keys()}
        cls.data[scope.SELF] = TEMPLATE

    def setUp(self):
        old, new = scope.row(b"old"), scope.row(b"new")
        base = dict.fromkeys(scope.EDITED | {PROOF, SHARD, "generated", scope.STEP4}, old)
        self.retry = {**base, scope.STEP4: scope.row(git(REPO, "show", scope.RETRY + ":" + scope.STEP4))}
        self.reviewed = {**self.retry, **dict.fromkeys(scope.ADDED | scope.EDITED, new),
                         scope.SELF: scope.row(TEMPLATE)}
        sealed = {**self.reviewed, scope.SELF: scope.row(scope.ci.seal(TEMPLATE, A))}
        generated = {**sealed, "generated": new}
        self.trees = {scope.BASE: base, scope.RETRY: self.retry, A: self.reviewed,
                      S: sealed, G: generated, M: generated.copy()}
        self.records = [[scope.RETRY, scope.BASE], [A, scope.RETRY], [S, A], [G, S], [M, scope.BASE, G]]

    def read(self, rows, path):
        return (self.old if rows is self.retry else self.data)[path]

    def verify(self, records):
        return scope.lineage(records[-1][0], A, records, self.trees.__getitem__, self.read,
                             {"generated", SHARD})

    def test_pins_and_classes(self):
        for commit, tree in ((scope.BASE, scope.BASE_TREE), (scope.RETRY, scope.RETRY_TREE)):
            self.assertEqual(scope.value(REPO, "rev-parse", commit + "^{tree}"), tree)
        self.assertEqual(sha256((REPO / scope.prior.SELF).read_bytes()).hexdigest(), scope.PREVIOUS_POLICY)
        rules = classification_rules(scope.load_bytes(self.data[scope.GRAPH]))
        for role, paths in scope.CLASSES.items():
            for path in paths:
                self.assertEqual(classify(rules, path), (role, "AUDIT_ONLY"))

    def test_seal_refresh_and_publication(self):
        for end in (3, 4, 5):
            self.assertEqual(self.verify(self.records[:end]), self.trees[self.records[end-1][0]])

    def test_no_reordering_or_extension(self):
        for bad in (self.records[:2], self.records[1:], self.records[:3] + [[G, A]],
                    self.records[:4] + [[M, G, scope.BASE]], self.records + [[A, M]]):
            with self.assertRaises(ValueError):
                self.verify(bad)

    def test_reject_out_of_scope_edits(self):
        for rev, path in ((scope.RETRY, scope.STEP4), (A, PROOF), (A, "extra"), (S, scope.SELF),
                          (S, PROOF), (G, SHARD), (G, "README.md"), (M, PROOF)):
            previous = self.trees[rev]
            with self.subTest(rev=rev, path=path), self.assertRaises(ValueError):
                self.trees[rev] = {**previous, path: scope.row(b"tampered")}
                self.verify(self.records)
            self.trees[rev] = previous

    def test_no_empty_generation_or_changed_receipts(self):
        self.trees[G] = self.trees[S]
        with self.assertRaises(ValueError):
            self.verify(self.records[:4])
        for path in scope.RECEIPTS:
            with self.subTest(path=path), self.assertRaises(ValueError):
                scope.check_authored(self.retry, self.reviewed,
                                     lambda rows, p: b"bad" if p == path else self.read(rows, p))
