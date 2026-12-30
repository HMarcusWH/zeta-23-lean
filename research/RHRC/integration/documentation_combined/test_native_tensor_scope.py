"""Check the exact native tensor scope, historical evidence and publication order."""

from hashlib import sha256
import unittest

from . import native_tensor_scope as scope
from .step4_native_continuation_scope import classification_rules, classify

REPO = scope.integrated.combined.REPO
A, S, G, B, T, M = (c * 40 for c in "123456")
PROOF = "research/S5Transfer/S5Transfer/Tensor.lean"
SHARD = min(scope.integrated.REGISTERED_SHARDS)
TEMPLATE = b'AUTHORED = "' + b'0' * 40 + b'"'


class NativeTensorControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old_graph = scope.git(REPO, "show", scope.BASE + ":" + scope.GRAPH)
        # These controls replay the original publication even after the dispatcher advances.
        cls.new_graph = scope.git(REPO, "show", scope.AUTHORED + ":" + scope.GRAPH)
        cls.pinned = {p: scope.git(REPO, "show", scope.AUTHORED + ":" + p) for p in scope.PINS}

    def setUp(self):
        self.history = list(zip(scope.PROOF_HISTORY, (scope.BASE, *scope.PROOF_HISTORY[:-1])))
        self.old, self.new = scope.row(b"old"), scope.row(b"new")
        self.base = dict.fromkeys(scope.EDITED | {PROOF, SHARD, "generated"}, self.old)
        self.authored = {**self.base, **dict.fromkeys(scope.ADDED | scope.EDITED, self.new),
                         scope.SELF: scope.row(TEMPLATE)}
        self.sealed = {**self.authored, scope.SELF: scope.row(scope.ci.seal(TEMPLATE, A))}
        self.generated = {**self.sealed, "generated": self.new}
        self.proof = {**self.base, **dict.fromkeys(scope.PROOF_FILES, self.new)}
        self.trees = {scope.BASE: self.base, scope.PROOF: self.proof,
                      A: self.authored, S: self.sealed, G: self.generated,
                      B: {**self.authored, "README.md": scope.row(b"corrected")}}
        self.trees[T] = {**self.trees[B], scope.SELF: scope.row(scope.ci.seal(TEMPLATE, B))}

    def read(self, rows, path):
        if path == "AGENTS.md":
            return b"Keep the original Markdown/JSON contracts"
        if path == scope.GRAPH:
            return self.old_graph if rows is self.base else self.new_graph
        if path == scope.SELF:
            return TEMPLATE
        return self.pinned.get(path, b"")

    def verify(self, records, authored=A):
        return scope.lineage(records[-1][0], authored, self.history + records, self.trees.__getitem__,
                             self.read, {"generated", SHARD})

    def test_exact_inventory_and_evidence(self):
        scope.check_authored(self.base, self.authored, self.read)
        for changes in ({"extra": self.new}, {PROOF: self.new}, {"generated": self.new},
                        {"README.md": self.old}, {scope.SELF: ("100755", *self.new[1:])}):
            with self.assertRaises(ValueError):
                scope.check_authored(self.base, {**self.authored, **changes}, self.read)
        for name in (PROOF, scope.ARCHIVE + "index.json"):
            with self.assertRaises(ValueError):
                scope.check_authored(self.base, {p: r for p, r in self.authored.items() if p != name}, self.read)
        for name in [*scope.PINS, scope.GRAPH]:
            with self.subTest(path=name), self.assertRaises(ValueError):
                scope.check_authored(self.base, self.authored,
                                     lambda rows, p: self.old_graph if p == name else self.read(rows, p))

    def test_parent_and_classes(self):
        self.assertEqual(scope.value(REPO, "rev-parse", scope.BASE + "^{tree}"), scope.BASE_TREE)
        self.assertEqual(sha256((REPO / scope.prior.SELF).read_bytes()).hexdigest(), scope.PREVIOUS_POLICY)
        rules = classification_rules(scope.load_bytes((REPO / scope.GRAPH).read_bytes()))
        for role, paths in scope.CLASSES.items():
            for path in paths:
                self.assertEqual(classify(rules, path), (role, "AUDIT_ONLY"))

    def test_seal_refresh_correction_and_publication(self):
        sealed = [(A, scope.PROOF), (S, A)]
        generated = sealed + [(G, S)]
        for path in (sealed, generated):
            tip = path[-1][0]
            self.trees[M] = self.trees[tip]
            self.verify(path)
            self.verify(path + [(M, scope.BASE, tip)])
            self.verify(path + [(B, tip), (T, B)], B)
            with self.assertRaises(ValueError):
                self.verify(path + [(B, tip), (T, B)])
        for bad in (sealed[:1], [(A, G), (S, A)], [(A, scope.PROOF), (G, A)],
                    generated + [(M, G, scope.BASE)], generated + [(M, G)]):
            with self.assertRaises(ValueError):
                self.verify(bad)

    def test_proof_history_and_inputs(self):
        records = [(A, scope.PROOF), (S, A)]
        self.verify(records)
        path = "research/NativeTensorStep4/NativeTensor/C1.lean"
        self.trees[A] = {**self.authored, path: self.old}
        with self.assertRaisesRegex(ValueError, "proof bytes"):
            self.verify(records)
        self.trees[A] = self.authored
        self.history.pop(0)
        with self.assertRaisesRegex(ValueError, "proof history"):
            self.verify(records)

    def test_no_hidden_edits(self):
        records = [(A, scope.PROOF), (S, A), (G, S), (M, scope.BASE, G)]
        self.trees[M] = self.generated
        for commit, path in ((S, "README.md"), (G, SHARD), (G, PROOF), (M, PROOF)):
            old = self.trees[commit]
            self.trees[commit] = {**old, path: scope.row(b"changed")}
            with self.assertRaises(ValueError):
                self.verify(records)
            self.trees[commit] = old


if __name__ == "__main__":
    unittest.main()
