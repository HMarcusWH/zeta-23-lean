"""Exercise both permitted S5 publication histories and reject unreviewed changes."""

import unittest

from . import s5_transfer_scope as scope


class S5TransferControls(unittest.TestCase):
    def setUp(self):
        self.old, self.new = scope.row(b"old"), scope.row(b"new")
        self.proof = "research/S5Transfer/S5Transfer/Closed.lean"
        self.shard = next(iter(scope.integrated.REGISTERED_SHARDS))
        self.active = {"generated", self.shard}
        self.base = dict.fromkeys(scope.EDITED | self.active | {self.proof}, self.old)
        self.authored = {**self.base, **dict.fromkeys(scope.ADDED | scope.EDITED, self.new)}
        self.sealed = {**self.authored, scope.SELF: scope.row(b"sealed")}
        self.generated = {**self.sealed, "generated": self.new}

    def test_exact_parent_and_inventory(self):
        scope.check_authored([scope.BASE], self.base, self.authored)
        for parents in ([], [scope.PUBLICATION_BASE], [scope.BASE, "other"]):
            with self.assertRaises(ValueError):
                scope.check_authored(parents, self.base, self.authored)
        for bad in ({**self.authored, "unreviewed": self.new}, {**self.authored, self.proof: self.new},
                    {**self.authored, "generated": self.new}, {**self.authored, scope.GRAPH: self.old},
                    {**self.authored, scope.SELF: ("100755", *self.new[1:])},
                    {p: r for p, r in self.authored.items() if p != self.proof},
                    {p: r for p, r in self.authored.items() if p != scope.SELF}):
            with self.assertRaises(ValueError):
                scope.check_authored([scope.BASE], self.base, bad)

    def test_tree_transitions(self):
        def check(kind, before, after):
            scope.check_transition(kind, before, after, self.sealed[scope.SELF], self.active)
        check("seal", self.authored, self.sealed)
        check("generated", self.sealed, self.generated)
        for tip in (self.sealed, self.generated):
            check("publication", tip, tip)
            with self.assertRaises(ValueError):
                check("publication", tip, {**tip, self.proof: self.new})
        with self.assertRaises(ValueError):
            check("seal", self.authored, self.generated)
        for bad in (self.sealed, {**self.generated, self.proof: self.new},
                    {**self.generated, self.shard: self.new}, {**self.generated, "extra": self.new},
                    {**self.generated, "generated": ("100755", *self.new[1:])}):
            with self.assertRaises(ValueError):
                check("generated", self.sealed, bad)

    def test_seal_then_optional_generation_and_publication(self):
        seal, child = ["seal", "authored"], ["generated", "seal"]
        main = scope.PUBLICATION_BASE
        publish = ["merge", main, "generated"]
        for path in ([seal], [seal, child]):
            for seq in (path, [*path, ["merge", main, path[-1][0]]]):
                result = scope.commit_sequence("authored", seq[-1][0], seq)
                self.assertEqual([x["commit"] for x in result], [x[0] for x in seq])
        for bad in ([], [child], [seal, ["merge", "seal", main]], [seal, ["merge", scope.BASE, "seal"]],
                    [seal, child, ["again", "generated"]], [seal, child, ["merge", main, "seal"]],
                    [seal, child, publish, ["again", "merge"]], [seal, child, publish, ["again", main, "merge"]]):
            with self.assertRaises(ValueError):
                scope.commit_sequence("authored", bad[-1][0] if bad else "authored", bad)
        with self.assertRaises(ValueError):
            scope.commit_sequence("authored", "other", [seal])


if __name__ == "__main__":
    unittest.main()
