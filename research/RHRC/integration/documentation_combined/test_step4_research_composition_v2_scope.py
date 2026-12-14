"""Reject source, graph, ancestry and historical-authority drift in composition V2."""

import copy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from . import step4_research_composition_v2_scope as scope


def obj(number):
    return (*scope.REGULAR, f"{number:040x}")


class CompositionV2Controls(unittest.TestCase):
    def setUp(self):
        self.base = {scope.GRAPH: obj(1), scope.SEMANTICS: obj(2), scope.DISPATCHER: obj(3),
                     "original-contract.json": obj(4), "frozen-fixture.lean": obj(5),
                     "generated.json": obj(6), "protected-shard.jsonl": obj(7),
                     "repair-source.py": obj(8), "old-repair-seal.json": obj(9)}
        self.repaired = {**self.base, "repair-source.py": obj(10), "new-repair-seal.json": obj(11),
                         scope.GRAPH: obj(12), scope.SEMANTICS: obj(2), scope.DISPATCHER: obj(14),
                         "generated.json": obj(15)}
        research = {"original-research.lean": obj(16), scope.predecessor.SELF: obj(17),
                    scope.predecessor.POLICY: obj(18), scope.QUALIFIER: obj(19),
                    scope.ROUTER: obj(20), scope.RESEARCH_WORKFLOW: obj(21)}
        research.update({path: obj(i + 30) for i, path in enumerate(sorted(scope.WORKFLOW_COPIES))})
        self.previous = {**self.base, **research,
                         scope.GRAPH: obj(22), scope.SEMANTICS: obj(23), scope.DISPATCHER: obj(24)}
        self.joined = scope.source_union(self.base, self.repaired, self.previous)
        self.postimages = {p: ("composed " + p).encode() for p in scope.POSTIMAGES}
        self.authored = {**self.joined, scope.SELF: obj(50), scope.TEST: obj(51),
                         scope.QUALIFIER: obj(52), scope.ROUTER: obj(53),
                         scope.RESEARCH_WORKFLOW: obj(54),
                         **{p: scope.row(raw) for p, raw in self.postimages.items()}}
        added = {p: list(self.authored[p]) for p in self.authored.keys() - self.joined.keys()}
        self.review = {"added": added,
                       "edited": {p: {"before": list(self.joined[p]), "after": list(self.authored[p])}
                                  for p in self.joined if self.joined[p] != self.authored[p]},
                       "file_classes": {p: "RESEARCH_EXECUTABLE" for p in added},
                       "standalone_module_roles": {}}
        self.ctx = {"base": self.base, "repaired": self.repaired,
                    "previous": self.previous, "joined": self.joined}
        self.template = b"V2 reviewed validator\n" + scope.pin(scope.UNSEALED)
        self.policy_raw = b'{"schema":"test-policy"}\n'
        self.digest = sha256(self.policy_raw).hexdigest()

    def author_check(self, authored=None, review=None, postimages=None):
        return scope.check_authored(self.ctx, self.authored if authored is None else authored,
                                   self.review if review is None else review,
                                   self.postimages if postimages is None else postimages)

    def sealed(self):
        return {**self.authored, scope.SELF: obj(60), scope.POLICY: obj(61)}

    def seal_check(self, current, validator=None, digest=None):
        expected = self.template.replace(scope.pin(scope.UNSEALED), scope.pin(self.digest))
        return scope.check_sealed(self.authored, current, {"generated.json"}, self.template,
                                 lambda p: self.policy_raw if p == scope.POLICY else
                                 (expected if validator is None else validator),
                                 self.digest if digest is None else digest)

    def test_exact_join_retains_complete_v1_history_and_new_repaired_products(self):
        for path in ("original-research.lean", scope.predecessor.SELF, scope.predecessor.POLICY):
            self.assertEqual(self.joined[path], self.previous[path])
        for path in ("repair-source.py", "new-repair-seal.json", "generated.json"):
            self.assertEqual(self.joined[path], self.repaired[path])
        self.assertEqual(self.author_check(), self.review["edited"])

    def test_duplicate_addition_deleted_parent_and_changed_historical_source_reject(self):
        repaired = {**self.repaired, "original-research.lean": self.previous["original-research.lean"]}
        with self.assertRaisesRegex(ValueError, "collides"):
            scope.source_union(self.base, repaired, self.previous)
        for side in ("repaired", "previous"):
            repaired, previous = dict(self.repaired), dict(self.previous)
            (repaired if side == "repaired" else previous).pop("original-contract.json")
            with self.subTest(side=side), self.assertRaisesRegex(ValueError, "deleted"):
                scope.source_union(self.base, repaired, previous)
        previous = {**self.previous, "frozen-fixture.lean": obj(99)}
        with self.assertRaisesRegex(ValueError, "historical|Historical"):
            scope.source_union(self.base, self.repaired, previous)

    def test_prior_composition_first_exact_new_repair_second_and_no_extra_parent(self):
        repaired = "1" * 40
        with patch.object(scope, "REPAIRED_HEAD", repaired):
            scope.expected_parents([scope.PREVIOUS, repaired])
            for parents in ([scope.RESEARCH, repaired], [repaired, scope.PREVIOUS],
                            [scope.PREVIOUS], [scope.PREVIOUS, scope.BASE],
                            [scope.PREVIOUS, repaired, "2" * 40]):
                with self.subTest(parents=parents), self.assertRaises(ValueError):
                    scope.expected_parents(parents)

    def test_placeholder_old_or_degenerate_repaired_identity_is_not_authority(self):
        for head in ("0" * 40, scope.BASE, scope.RESEARCH, scope.PREVIOUS, "not-a-hash"):
            with patch.multiple(scope, REPAIRED_HEAD=head, REPAIRED_TREE="1" * 40,
                                REPAIRED_POLICY="1" * 64), self.assertRaises(ValueError):
                scope.configured()
        with patch.multiple(scope, REPAIRED_HEAD="1" * 40, REPAIRED_TREE="2" * 40,
                            REPAIRED_POLICY="3" * 64):
            scope.configured()

    def test_dispatcher_requires_both_immutable_ancestries_before_historical_routes(self):
        before = f'    repair_v2_base = "{scope.BASE}"\n'.encode()
        with patch.object(scope, "REPAIRED_HEAD", "1" * 40):
            after = scope.dispatcher_postimage(before)
        self.assertLess(after.index(b"from . import step4_research_composition_v2_scope"),
                        after.index(b"from . import step4_research_composition_scope"))
        self.assertLess(after.index(b"from . import step4_research_composition_scope"), after.index(before))
        self.assertIn(b"composition_ancestor(composition_v2_previous) and composition_ancestor(composition_v2_repaired)", after)
        # Removing the marker cannot remove or change the ancestry-first route.
        before_marker = after.split(b"STEP4_RESEARCH_COMPOSITION_V2_SCOPE.json", 1)[0]
        self.assertIn(b"return step4_research_composition_v2_scope.inspect", before_marker)
        for bad in (b"different dispatcher", before + before, after):
            with self.assertRaises(ValueError):
                scope.dispatcher_postimage(bad)

    def test_review_cannot_mutate_research_contract_fixtures_old_seals_or_generated_state(self):
        for path in ("original-contract.json", "frozen-fixture.lean", "original-research.lean",
                     "old-repair-seal.json", "new-repair-seal.json", scope.predecessor.SELF,
                     scope.predecessor.POLICY, "generated.json", "protected-shard.jsonl"):
            authored = {**self.authored, path: obj(99)}
            review = copy.deepcopy(self.review)
            review["edited"][path] = {"before": list(self.joined[path]), "after": list(obj(99))}
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "unreviewable"):
                self.author_check(authored, review)

    def test_source_mode_added_inventory_and_exact_preimage_postimage_are_mandatory(self):
        for field in ("before", "after"):
            review = copy.deepcopy(self.review)
            review["edited"][scope.ROUTER][field] = list(obj(99))
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "reviewed preimages"):
                self.author_check(review=review)
        for authored in ({**self.authored, "injected.py": obj(99)},
                         {**self.authored, scope.POLICY: obj(99)}):
            with self.assertRaises(ValueError):
                self.author_check(authored=authored)
        authored = {**self.authored, scope.ROUTER: ("100755", "blob", "a" * 40)}
        review = copy.deepcopy(self.review)
        review["edited"][scope.ROUTER]["after"] = list(authored[scope.ROUTER])
        with self.assertRaisesRegex(ValueError, "mode"):
            self.author_check(authored, review)

    def test_all_eight_workflows_and_all_three_collisions_are_exact_derivations(self):
        self.assertEqual(len(scope.WORKFLOW_COPIES), 8)
        self.assertEqual(len(scope.POSTIMAGES), 11)
        for path in scope.POSTIMAGES:
            postimages = {**self.postimages, path: b"modified derivation"}
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "exact parent-union"):
                self.author_check(postimages=postimages)
        with self.assertRaisesRegex(ValueError, "census"):
            self.author_check(postimages={scope.GRAPH: b"partial output"})

    def test_only_mutable_canonical_products_can_change_after_exact_seal(self):
        self.assertEqual(self.seal_check(self.sealed()), set())
        self.assertEqual(self.seal_check({**self.sealed(), "generated.json": obj(99)}), {"generated.json"})
        for path in ("original-research.lean", scope.predecessor.POLICY, "new-repair-seal.json",
                     scope.ROUTER, scope.GRAPH, "protected-shard.jsonl"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.seal_check({**self.sealed(), path: obj(99)})
        removed = self.sealed()
        removed.pop(scope.POLICY)
        for current in (removed, {**self.sealed(), "extra.py": obj(99)}):
            with self.assertRaises(ValueError):
                self.seal_check(current)
        for validator, digest in ((b"rewritten validator", self.digest), (None, scope.UNSEALED)):
            with self.assertRaises(ValueError):
                self.seal_check(self.sealed(), validator, digest)

    def test_a_real_seal_only_commit_and_linear_generated_successors_are_required(self):
        authored, seal, generated = "1" * 40, "2" * 40, "3" * 40
        steps = [(seal, [authored], {scope.SELF, scope.POLICY}),
                 (generated, [seal], {"generated.json"})]
        self.assertEqual(scope.check_lineage_steps(authored, steps, {"generated.json"}), seal)
        for bad in ([], [(seal, [authored], {scope.SELF, scope.POLICY, "generated.json"})],
                    [(seal, [authored, "4" * 40], {scope.SELF, scope.POLICY})],
                    [steps[0], (generated, [authored], {"generated.json"})],
                    [steps[0], (generated, [seal], {scope.POLICY})],
                    [steps[0], (generated, [seal], {"protected-shard.jsonl"})]):
            with self.subTest(steps=bad), self.assertRaises(ValueError):
                scope.check_lineage_steps(authored, bad, {"generated.json"})

    def test_transient_authored_change_cannot_be_hidden_by_restoring_the_final_tree(self):
        authored, seal, changed, restored = (str(n) * 40 for n in range(1, 5))
        steps = [(seal, [authored], {scope.SELF, scope.POLICY}),
                 (changed, [seal], {scope.ROUTER}), (restored, [changed], {scope.ROUTER})]
        with self.assertRaisesRegex(ValueError, "post-seal history"):
            scope.check_lineage_steps(authored, steps, {"generated.json"})

    def test_every_intermediate_tree_keeps_inventory_modes_and_exact_policy_digest(self):
        expected = self.template.replace(scope.pin(scope.UNSEALED), scope.pin(self.digest))
        reader = lambda commit, path: self.policy_raw if path == scope.POLICY else expected
        current = self.sealed()
        scope.check_history_snapshots(self.authored, [("seal", current), ("generated", current)],
                                      {"generated.json"}, self.template, reader, self.digest)
        missing = dict(current)
        missing.pop("generated.json")
        linked = {**current, "generated.json": ("120000", "blob", "f" * 40)}
        for intermediate in (missing, linked, {**current, "unexpected.json": obj(99)}):
            snapshots = [("seal", current), ("temporary", intermediate), ("restored", current)]
            with self.assertRaises(ValueError):
                scope.check_history_snapshots(self.authored, snapshots, {"generated.json"},
                                              self.template, reader, self.digest)
        def altered_policy(commit, path):
            return b"different policy" if commit == "temporary" and path == scope.POLICY else reader(commit, path)
        with self.assertRaisesRegex(ValueError, "policy digest"):
            scope.check_history_snapshots(self.authored, [("seal", current), ("temporary", current),
                                          ("restored", current)], {"generated.json"},
                                          self.template, altered_policy, self.digest)


class ParentGraphControls(unittest.TestCase):
    def test_union_retains_parent_rule_order_and_rejects_rewrites_or_duplicate_ids(self):
        base = {"schema": "graph", "rules": [{"id": "frozen", "pattern": "frozen"}]}
        repaired = {**base, "rules": [{"id": "repair", "pattern": "repair"}, *base["rules"]]}
        previous = {**base, "rules": [{"id": "research", "pattern": "research"}, *base["rules"]]}
        union = scope.graph_union(*(scope.encode(x) for x in (base, repaired, previous)))
        self.assertEqual([x["id"] for x in union["rules"]], ["research", "repair", "frozen"])
        for bad in ({**repaired, "schema": "changed"},
                    {**repaired, "rules": list(reversed(repaired["rules"]))},
                    {**repaired, "rules": [{"id": "research"}, *base["rules"]]}):
            with self.assertRaises(ValueError):
                scope.graph_union(*(scope.encode(x) for x in (base, bad, previous)))

    def test_semantic_union_never_replaces_any_inherited_role(self):
        base = {"schema": "roles", "standalone_module_roles": {"Frozen": "CANDIDATE"},
                "reachable_module_roles": {"Reachable": "CANDIDATE"}}
        repaired = {**base, "standalone_module_roles": {**base["standalone_module_roles"], "Repair": "CANDIDATE"}}
        previous = {**base, "standalone_module_roles": {**base["standalone_module_roles"], "Research": "CANDIDATE"}}
        union = scope.semantics_union(*(scope.encode(x) for x in (base, repaired, previous)))
        self.assertEqual(set(union["standalone_module_roles"]), {"Frozen", "Repair", "Research"})
        for roles in ({"Frozen": "PROMOTED"}, {"Research": "CANDIDATE"},
                      {"Frozen": "CANDIDATE", "Research": "CANDIDATE"},
                      {"Frozen": "CANDIDATE", "Reachable": "CANDIDATE"}):
            bad = {**repaired, "standalone_module_roles": roles}
            with self.assertRaises(ValueError):
                scope.semantics_union(*(scope.encode(x) for x in (base, bad, previous)))

    def test_router_reconstruction_uses_reviewed_git_bytes_despite_later_worktree_changes(self):
        qualifier = b"VALUE = 'original-reviewed-value'\n"
        router = ("import qualify_research\nKEYS = " + repr(scope.WORKFLOW_KEYS) +
                  "\nVALUE = qualify_research.VALUE\n").encode()
        blobs = {scope.row(raw)[2]: raw for raw in (qualifier, router)}
        ctx = {"joined": {scope.QUALIFIER: scope.row(qualifier), scope.ROUTER: scope.row(router)}}
        with tempfile.TemporaryDirectory() as work:
            repo = Path(work)
            for path in (scope.QUALIFIER, scope.ROUTER):
                target = repo / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text("raise RuntimeError('unreviewed worktree code')\n")
            with patch.object(scope, "git", side_effect=lambda r, *args: blobs[args[-1]]):
                self.assertEqual(scope.load_router(repo, ctx, {"edited": {}}).VALUE,
                                 "original-reviewed-value")
            with patch.object(scope, "git", return_value=b"changed blob"):
                with self.assertRaisesRegex(ValueError, "bytes differ"):
                    scope.load_router(repo, ctx, {"edited": {}})


if __name__ == "__main__":
    unittest.main()
