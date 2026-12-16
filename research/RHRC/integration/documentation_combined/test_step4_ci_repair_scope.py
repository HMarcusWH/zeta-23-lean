"""Negative controls for the native CI repair and generated publication."""

import unittest
from . import step4_ci_repair_scope as scope


class RepairControls(unittest.TestCase):
    def setUp(self):
        self.old = scope.row(b"old")
        self.new = scope.row(b"new")
        self.proof = "Zeta23/Proof.lean"
        self.shard = next(iter(scope.integrated.REGISTERED_SHARDS))
        self.active = {"generated", self.shard}
        self.base = dict.fromkeys(scope.EDITED | self.active | {self.proof}, self.old)
        self.authored = {**self.base, **dict.fromkeys(scope.ADDED | scope.EDITED, self.new)}
        self.sealed = {**self.authored, scope.SELF: scope.row(b"sealed")}
        self.generated = {**self.sealed, "generated": self.new}

    def test_exact_review_inventory_and_ancestry(self):
        scope.check_authored([scope.BASE], self.base, self.authored)
        for parents in ([], [scope.PUBLICATION_BASE], [scope.BASE, "second"]):
            with self.assertRaises(ValueError):
                scope.check_authored(parents, self.base, self.authored)
        for bad in ({**self.authored, self.proof: self.new}, {**self.authored, "extra": self.new},
                    {**self.authored, scope.SELF: ("100755", *self.new[1:])},
                    {**self.authored, scope.prior.DISPATCHER: self.old},
                    {p: r for p, r in self.authored.items() if p != self.proof},
                    {p: r for p, r in self.authored.items() if p != scope.SELF}):
            with self.assertRaises(ValueError):
                scope.check_authored([scope.BASE], self.base, bad)

    def test_seal_substitutes_exactly_one_pin(self):
        template = b'AUTHORED = "' + b'0' * 40 + b'"'
        self.assertEqual(scope.seal(template, "a" * 40), template.replace(b"0", b"a"))
        for raw, pin in ((template * 2, "a" * 40), (b"", "a" * 40),
                         (template, "0" * 40), (template, "a" * 39), (template, "g" * 40)):
            with self.assertRaises(ValueError):
                scope.seal(raw, pin)

    def test_generated_and_publication_boundaries(self):
        def check(kind, before, after):
            scope.check_transition(kind, before, after, self.sealed[scope.SELF], self.active)
        check("seal", self.authored, self.sealed)
        check("generated", self.sealed, self.generated)
        check("publication", self.generated, self.generated)
        with self.assertRaises(ValueError):
            check("seal", self.authored, self.generated)
        with self.assertRaises(ValueError):
            check("publication", self.generated, self.sealed)
        for bad in (self.sealed, {**self.generated, self.proof: self.new},
                    {**self.generated, self.shard: self.new}, {**self.generated, "extra": self.new},
                    {**self.generated, "generated": ("100755", *self.new[1:])},
                    {p: r for p, r in self.generated.items() if p != "generated"}):
            with self.assertRaises(ValueError):
                check("generated", self.sealed, bad)

    def test_publication_order_and_exact_parents(self):
        seal = ["seal", "authored"]
        child = ["generated", "seal"]
        merge = ["merge", scope.PUBLICATION_BASE, "generated"]
        full = [seal, child, merge]
        for n in (1, 2, 3):
            self.assertEqual([x["kind"] for x in scope.commit_sequence(
                "authored", full[n-1][0], full[:n])], ["seal", "generated", "publication"][:n])
        for bad in ([], [child], [seal, ["merge", scope.PUBLICATION_BASE, "seal"]],
                    [seal, child, ["merge", scope.prior.BASE, "generated"]],
                    [seal, child, ["merge", scope.PUBLICATION_BASE, "seal"]],
                    [seal, child, ["merge", "generated", scope.PUBLICATION_BASE]],
                    [seal, child, ["again", "generated"]], [*full, ["again", "merge"]],
                    [*full, ["again", scope.PUBLICATION_BASE, "merge"]]):
            with self.assertRaises(ValueError):
                scope.commit_sequence("authored", bad[-1][0] if bad else "authored", bad)
        with self.assertRaises(ValueError):
            scope.commit_sequence("authored", "other", full)

    def test_round4_receipt_successor_is_separate_and_exact(self):
        from . import step4_opica_receipt_scope as receipt
        before = dict.fromkeys(receipt.EDITED | {scope.SELF, self.shard, self.proof, "generated"}, self.old)
        authored = {**before, **dict.fromkeys(receipt.EDITED | {receipt.SELF}, self.new)}
        receipt.check_authored([receipt.BASE], before, authored)
        for parents in ([], [scope.BASE], [scope.AUTHORED], [receipt.BASE, "second"]):
            with self.assertRaises(ValueError):
                receipt.check_authored(parents, before, authored)
        for bad in ({**authored, path: self.new} for path in (scope.SELF, self.shard, self.proof, "extra")):
            with self.assertRaises(ValueError):
                receipt.check_authored([receipt.BASE], before, bad)
        for path in receipt.EDITED | {receipt.SELF}:
            with self.assertRaises(ValueError):
                receipt.check_authored([receipt.BASE], before,
                                       {k: v for k, v in authored.items() if k != path})
        pin = scope.row(b"sealed")
        sealed = {**authored, receipt.SELF: pin}
        generated = {**sealed, "generated": self.new}
        receipt.check_transition("seal", authored, sealed, pin, self.active)
        receipt.check_transition("generated", sealed, generated, pin, self.active)
        receipt.check_transition("publication", generated, generated, pin, self.active)
        for kind, old, bad in (("seal", authored, {**authored, scope.SELF: pin}),
                               ("seal", authored, generated), ("generated", sealed, sealed),
                               ("generated", sealed, {**generated, self.shard: self.new}),
                               ("publication", generated, {**generated, self.proof: self.new})):
            with self.assertRaises(ValueError):
                receipt.check_transition(kind, old, bad, pin, self.active)

    def test_period_inventory(self):
        from . import step4_opica_receipt_scope as period
        before = dict.fromkeys(period.PERIOD_EDITS | {self.shard}, self.old)
        after = {**before, **dict.fromkeys(period.PERIOD_EDITS, self.new)}
        period.check_period_edits([period.PERIOD_BASE], before, after)
        for bad in ({**after, self.shard: self.new}, {**after, "extra": self.new},
                    *({**after, path: self.old} for path in period.PERIOD_EDITS)):
            with self.assertRaises(ValueError):
                period.check_period_edits([period.PERIOD_BASE], before, bad)
        with self.assertRaises(ValueError):
            period.check_period_edits([period.BASE], before, after)

    def test_shared_provider_stage(self):
        from pathlib import Path
        import sys
        from unittest.mock import patch
        root = Path(__file__).resolve().parents[4]
        with patch.object(sys, "path", [str(root / "verification/step4-pr333"), *sys.path]):
            import replay_execution as replay
            import replay_intake_transition as transition
        prefix = transition.PREFIX
        empty = prefix + "M53EmptyCompletion.lean"
        other = prefix + "M53ActualPeriodComplement.lean"
        def authenticate(head, provider, records):
            if empty in provider["source_blobs"]:
                self.assertIn(other, provider["source_blobs"])
                records.update({p: {"effective_blob": "checked"} for p in (empty, other)})
        with patch.object(replay, "authenticate_research_intake", authenticate):
            transitions = {}
            shared = replay.authenticate_shared_sources("head", "continuation-m54-sharp-handoff", transitions)
            self.assertEqual(shared[empty], "checked")
            self.assertEqual(set(transitions), {empty})
            self.assertNotIn(other, shared)
        for path, digest in transition.PERIOD_BLOBS.items():
            self.assertEqual(transition.git(root, "hash-object", path).decode().strip(), digest)
