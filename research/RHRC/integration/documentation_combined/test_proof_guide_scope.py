"""Check the proof guide's source inventory and publication boundaries."""

from hashlib import sha256
import json
import re
import unittest

from . import proof_guide_scope as scope

REPO = scope.integrated.combined.REPO


class ProofGuideControls(unittest.TestCase):
    def setUp(self):
        self.old, self.new = scope.row(b"old"), scope.row(b"new")
        self.proof = "research/S5Transfer/S5Transfer/Tensor.lean"
        self.shard = next(iter(scope.integrated.REGISTERED_SHARDS))
        self.active = {"generated", self.shard}
        self.base = dict.fromkeys(scope.EDITED | self.active | {self.proof}, self.old)
        self.authored = {**self.base, **dict.fromkeys(scope.ADDED | scope.EDITED, self.new)}
        self.sealed = {**self.authored, scope.SELF: scope.row(b"sealed")}
        self.generated = {**self.sealed, "generated": self.new}

    def test_exact_inventory(self):
        scope.check_authored([scope.BASE], self.base, self.authored)
        with self.assertRaises(ValueError):
            scope.check_authored([scope.prior.BASE], self.base, self.authored)
        for bad in ({**self.authored, "extra": self.new}, {**self.authored, self.proof: self.new},
                    {**self.authored, "generated": self.new}, {**self.authored, "README.md": self.old},
                    {**self.authored, "PROOFS.md": ("100755", *self.new[1:])},
                    {p: r for p, r in self.authored.items() if p != "PROOFS.md"},
                    {p: r for p, r in self.authored.items() if p != self.proof}):
            with self.assertRaises(ValueError):
                scope.check_authored([scope.BASE], self.base, bad)

    def test_parent_order(self):
        seal, child = ["seal", "authored"], ["generated", "seal"]
        merge = ["merge", scope.BASE, "generated"]
        for path in ([seal], [seal, child]):
            for seq in (path, [*path, ["merge", scope.BASE, path[-1][0]]]):
                steps = scope.commit_sequence("authored", seq[-1][0], seq)
                self.assertEqual([x["commit"] for x in steps], [x[0] for x in seq])
        for bad in ([], [child], [seal, ["merge", "seal", scope.BASE]],
                    [seal, ["merge", scope.prior.BASE, "seal"]], [seal, child, ["again", "generated"]],
                    [seal, child, merge, ["again", "merge"]]):
            with self.assertRaises(ValueError):
                scope.commit_sequence("authored", bad[-1][0] if bad else "authored", bad)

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
        for bad in (self.sealed, {**self.generated, self.shard: self.new},
                    {**self.generated, self.proof: self.new}, {**self.generated, "PROOFS.md": self.old}):
            with self.assertRaises(ValueError):
                check("generated", self.sealed, bad)

    def test_pins_and_additive_graph_rules(self):
        self.assertEqual(scope.value(REPO, "rev-parse", scope.BASE + "^{tree}"), scope.BASE_TREE)
        for path, digest in {**scope.CONTROLS, scope.prior.SELF: scope.PREVIOUS_POLICY}.items():
            self.assertEqual(sha256((REPO / path).read_bytes()).hexdigest(), digest)
        old = json.loads(scope.git(REPO, "show", scope.BASE + ":" + scope.GRAPH))
        current = json.loads((REPO / scope.GRAPH).read_bytes())
        self.assertEqual({**current, "rules": current["rules"][2:]}, old)
        rules = scope.prior.classification_rules(current)
        for path in scope.ADDED:
            role = "DOCUMENTATION" if path == "PROOFS.md" else "RESEARCH_EXECUTABLE"
            self.assertEqual(scope.prior.classify(rules, path), (role, "AUDIT_ONLY"))

    def test_catalog_names_match_source(self):
        # Count explicit declarations only. Exclude comparator aliases, challenge
        # placeholders, anonymous examples and conditional receivers.
        lines = scope.value(REPO, "grep", "-h", "-E", r"^theorem [^ ]+ : (_root_\.)?RiemannHypothesis :=",
                            scope.BASE, "--", "Zeta23/*.lean", "Zeta23Arithmetic/*.lean",
                            "Zeta23WindowArithmetic/*.lean", "research/S5Transfer/*.lean").splitlines()
        names = {line.split()[1] for line in lines}
        self.assertEqual((len(lines), len(names)), (29, 29))
        guide = (REPO / "PROOFS.md").read_text(encoding="utf-8").replace(r"\_", "_")
        self.assertEqual(names - set(re.findall(r"\w+", guide)), set())


if __name__ == "__main__":
    unittest.main()
