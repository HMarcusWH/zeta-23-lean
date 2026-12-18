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
        epochs = [(period.PERIOD_BASE, period.PERIOD_EDITS),
                  (period.PERIOD_V2_BASE, period.PERIOD_V2_EDITS),
                  (period.PERIOD_V3_BASE, period.PERIOD_V3_EDITS)]
        self.assertEqual(len(period.PERIOD_INVENTORIES), len(epochs))
        with self.assertRaises(ValueError):
            period.check_period_edits(["unknown"], {}, {}, base="unknown")
        for base, edits in epochs:
            before = dict.fromkeys(edits | {self.shard}, self.old)
            after = {**before, **dict.fromkeys(edits, self.new)}
            period.check_period_edits([base], before, after, base=base)
            for bad in ({**after, self.shard: self.new}, {**after, "extra": self.new},
                        {**after, period.SELF: ("100755", *self.new[1:])},
                        *({**after, path: self.old} for path in edits)):
                with self.assertRaises(ValueError):
                    period.check_period_edits([base], before, bad, base=base)
            for parents in ([period.BASE], [base, "second"]):
                with self.assertRaises(ValueError):
                    period.check_period_edits(parents, before, after, base=base)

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

    def test_period_replay_and_handoff_sources(self):
        from pathlib import Path
        import sys
        from unittest.mock import patch
        from . import step4_opica_receipt_scope as period
        root = Path(__file__).resolve().parents[4]
        with patch.object(sys, "path", [str(root / "verification/step4-pr333"), *sys.path]):
            import replay_execution as replay
            import replay_intake_transition as transition
        self.assertEqual(transition.PERIOD_V2_BASE, period.PERIOD_V2_BASE)
        self.assertEqual(transition.PERIOD_V3_BASE, period.PERIOD_V3_BASE)
        head = transition.git(root, "rev-parse", "HEAD").decode().strip()
        paths = {path for path in period.PERIOD_V2_EDITS if path.endswith(".lean")}
        changed = {path for path in period.PERIOD_V3_EDITS if path.endswith(".lean")}
        self.assertEqual(paths, transition.PERIOD_V2_BLOBS.keys() | transition.HANDOFFS.keys())
        self.assertEqual(transition.PERIOD_BLOBS.keys(), transition.PERIOD_V2_BLOBS.keys())
        self.assertEqual(changed, transition.PERIOD_V3_BLOBS.keys())
        self.assertTrue(transition.PERIOD_V2_BLOBS.keys() <= changed <= paths)

        def check_successor(base, target, path, frozen, owner):
            current = transition.authenticate(root, target, path, frozen, owner)
            self.assertEqual(current["effective_blob"],
                             transition.git(root, "rev-parse", target + ":" + path).decode().strip())
            self.assertFalse(current["proof_acceptance"])
            self.assertFalse(current["scientific_admission"])
            for blob, who in [(frozen, "other"), ("0" * 40, owner)]:
                with self.assertRaises(ValueError):
                    transition.authenticate(root, target, path, blob, who)
            # Reverting the proof at this target must fail, even though the
            # same bytes were valid at its exact predecessor.
            real_git = transition.git
            def rollback(repo, *args):
                return real_git(repo, *(base + ":" + path if a == target + ":" + path else a
                                        for a in args))
            with patch.object(transition, "git", rollback), self.assertRaises(ValueError):
                transition.authenticate(root, target, path, frozen, owner)
            return current

        for path in sorted(paths):
            provider = replay.RESEARCH_INTAKES[replay.RESEARCH_SOURCE_SCOPES[path]]
            frozen = provider["source_blobs"][path]
            owner = provider["owner"]
            with self.subTest(path=path):
                prior = transition.authenticate(root, period.PERIOD_V2_BASE, path, frozen, owner)
                v2 = check_successor(period.PERIOD_V2_BASE, period.PERIOD_V3_BASE, path, frozen, owner)
                if path in transition.PERIOD_BLOBS:
                    self.assertEqual(prior["effective_blob"], transition.PERIOD_BLOBS[path])
                    self.assertEqual(v2["period_v1_blob"], prior["effective_blob"])
                    self.assertEqual(v2["effective_blob"], transition.PERIOD_V2_BLOBS[path])
                else:
                    self.assertIsNone(prior)
                if path in changed:
                    current = check_successor(period.PERIOD_V3_BASE, head, path, frozen, owner)
                    self.assertEqual(current, {**v2, "period_v3_predecessor": period.PERIOD_V3_BASE,
                                               "period_v2_blob": v2["effective_blob"],
                                               "effective_blob": transition.PERIOD_V3_BLOBS[path]})
                else:
                    current = check_successor(period.PERIOD_V2_BASE, head, path, frozen, owner)
                    self.assertEqual(current, v2)
                self.assertEqual(current["effective_blob"],
                                 transition.git(root, "hash-object", path).decode().strip())
