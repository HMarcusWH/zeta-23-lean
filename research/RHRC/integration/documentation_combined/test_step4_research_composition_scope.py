"""DRAFT negative controls for the exact two-parent source composition."""

import copy
import unittest
from unittest.mock import patch

if __package__:
    from . import step4_research_composition_scope as scope
else:
    import step4_research_composition_scope as scope


def obj(number):
    return (*scope.REGULAR, f"{number:040x}")


class CompositionControls(unittest.TestCase):
    def setUp(self):
        self.base = {scope.GRAPH: obj(1), scope.SEMANTICS: obj(2), scope.DISPATCHER: obj(3),
                     "original-fixture.lean": obj(4), "repaired-math.lean": obj(5),
                     "generated.json": obj(6), "protected-shard.jsonl": obj(7)}
        self.repaired = {**self.base, "repaired-math.lean": obj(8), "repair-helper.py": obj(9),
                         scope.GRAPH: obj(10), scope.SEMANTICS: obj(11), scope.DISPATCHER: obj(12),
                         "generated.json": obj(13)}
        self.research = {**self.base, "original-research.md": obj(14), "original-new-lean.lean": obj(15),
                         scope.GRAPH: obj(16), scope.SEMANTICS: obj(17), scope.DISPATCHER: obj(18)}
        self.joined = scope.source_union(self.base, self.repaired, self.research)
        self.postimages = {p: ("composed " + p).encode() for p in scope.EDITS}
        self.authored = {**self.joined, scope.SELF: obj(19), scope.TEST: obj(20),
                         "qualification.py": obj(21),
                         **{p: scope.row(raw) for p, raw in self.postimages.items()}}
        added = {p: list(self.authored[p]) for p in self.authored.keys() - self.joined.keys()}
        self.review = {"added": added,
                       "edited": {p: {"base": list(self.base[p]), "repaired": list(self.repaired[p]),
                                      "research": list(self.research[p]),
                                      "after": list(scope.row(self.postimages[p]))}
                                  for p in sorted(scope.EDITS)},
                       "file_classes": {p: "RESEARCH_EXECUTABLE" for p in added},
                       "standalone_module_roles": {}}
        self.ctx = {"base": self.base, "repaired": self.repaired,
                    "research": self.research, "joined": self.joined}
        self.template = b"reviewed validator\n" + scope.pin(scope.UNSEALED)
        self.digest = "a" * 64

    def author_check(self, authored=None, review=None, postimages=None):
        return scope.check_authored(self.ctx, self.authored if authored is None else authored,
            self.review if review is None else review,
            self.postimages if postimages is None else postimages)

    def sealed(self):
        return {**self.authored, scope.SELF: obj(22), scope.POLICY: obj(23)}

    def seal_check(self, current, validator=None, digest=None):
        expected = self.template.replace(scope.pin(scope.UNSEALED), scope.pin(self.digest))
        return scope.check_sealed(self.authored, current, {"generated.json"}, self.template,
            lambda p: expected if validator is None else validator,
            self.digest if digest is None else digest)

    def test_exact_merge_keeps_both_source_parents_and_current_repaired_products(self):
        self.assertEqual(self.joined["repaired-math.lean"], self.repaired["repaired-math.lean"])
        self.assertEqual(self.joined["original-new-lean.lean"], self.research["original-new-lean.lean"])
        self.assertEqual(self.joined["generated.json"], self.repaired["generated.json"])
        self.assertEqual(self.author_check(), self.review["edited"])

    def test_research_addition_collision_rejects_even_when_blob_is_equal(self):
        repaired = {**self.repaired, "original-new-lean.lean": self.research["original-new-lean.lean"]}
        with self.assertRaisesRegex(ValueError, "collides"):
            scope.source_union(self.base, repaired, self.research)

    def test_deleted_parent_path_and_unexpected_research_edit_reject(self):
        for side in ("repaired", "research"):
            repaired, research = dict(self.repaired), dict(self.research)
            (repaired if side == "repaired" else research).pop("original-fixture.lean")
            with self.subTest(side=side), self.assertRaises(ValueError):
                scope.source_union(self.base, repaired, research)
        research = {**self.research, "original-fixture.lean": obj(100)}
        with self.assertRaisesRegex(ValueError, "inherited-source delta"):
            scope.source_union(self.base, self.repaired, research)

    def test_added_research_symlink_rejects(self):
        research = {**self.research, "original-research.md": ("120000", "blob", "a" * 40)}
        with self.assertRaisesRegex(ValueError, "regular"):
            scope.source_union(self.base, self.repaired, research)

    def test_unreviewed_authored_addition_omission_or_policy_rejects(self):
        missing = dict(self.authored)
        missing.pop("original-research.md")
        for authored in ({**self.authored, "unreviewed.py": obj(100)}, missing,
                         {**self.authored, scope.POLICY: obj(100)}):
            with self.assertRaises(ValueError):
                self.author_check(authored)

    def test_neither_parent_source_nor_parent_canonical_state_can_change_in_authored_merge(self):
        for path in ("original-fixture.lean", "repaired-math.lean", "repair-helper.py",
                     "original-research.md", "original-new-lean.lean", "generated.json",
                     "protected-shard.jsonl"):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "parent source or canonical"):
                self.author_check({**self.authored, path: obj(100)})

    def test_collision_preimages_and_postimages_are_reviewed_exactly(self):
        for key in ("base", "repaired", "research", "after"):
            review = copy.deepcopy(self.review)
            review["edited"][scope.DISPATCHER][key] = list(obj(100))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "collision review"):
                self.author_check(review=review)
        with self.assertRaisesRegex(ValueError, "parent source or canonical"):
            self.author_check({**self.authored, scope.GRAPH: obj(100)})
        with self.assertRaisesRegex(ValueError, "postimage census"):
            self.author_check(postimages={scope.GRAPH: b"one collision only"})

    def test_added_support_bytes_and_modes_are_pinned(self):
        with self.assertRaisesRegex(ValueError, "added support inventory"):
            self.author_check({**self.authored, "qualification.py": obj(100)})
        authored = {**self.authored, "qualification.py": ("100755", "blob", "a" * 40)}
        review = copy.deepcopy(self.review)
        review["added"]["qualification.py"] = list(authored["qualification.py"])
        with self.assertRaisesRegex(ValueError, "support mode"):
            self.author_check(authored, review)

    def test_research_first_parent_and_exact_repair_second_parent_required(self):
        repaired = "1" * 40
        with patch.object(scope, "REPAIRED_HEAD", repaired):
            scope.expected_parents([scope.RESEARCH, repaired])
            for parents in ([repaired, scope.RESEARCH], [scope.RESEARCH], [repaired],
                            [scope.RESEARCH, scope.BASE], [scope.RESEARCH, repaired, "2" * 40]):
                with self.subTest(parents=parents), self.assertRaises(ValueError):
                    scope.expected_parents(parents)

    def test_placeholder_and_degenerate_repaired_identities_fail_closed(self):
        with patch.multiple(scope, REPAIRED_HEAD="0" * 40, REPAIRED_TREE="0" * 40,
                            REPAIRED_POLICY="0" * 64):
            with self.assertRaisesRegex(ValueError, "Unconfigured"):
                scope.configured()
        with patch.multiple(scope, REPAIRED_HEAD=scope.RESEARCH,
                            REPAIRED_TREE="1" * 40, REPAIRED_POLICY="1" * 64):
            with self.assertRaisesRegex(ValueError, "separate"):
                scope.configured()

    def test_dispatcher_transition_precedes_repair_and_cannot_repeat(self):
        before = f'    repair_base = "{scope.BASE}"\n'.encode()
        after = scope.dispatcher_postimage(before)
        self.assertLess(after.index(b"from . import step4_research_composition_scope"), after.index(before))
        self.assertIn(b"composition_ancestor(composed_research) and composition_ancestor(composed_repair)", after)
        for bad in (b"unknown dispatcher", before + before, after):
            with self.assertRaises(ValueError):
                scope.dispatcher_postimage(bad)

    def test_seal_and_only_mutable_canonical_successors_pass(self):
        self.assertEqual(self.seal_check(self.sealed()), set())
        self.assertEqual(self.seal_check({**self.sealed(), "generated.json": obj(100)}), {"generated.json"})
        for path in ("original-fixture.lean", "repaired-math.lean", "original-research.md",
                     "original-new-lean.lean", "protected-shard.jsonl", scope.GRAPH, scope.DISPATCHER):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.seal_check({**self.sealed(), path: obj(100)})

    def test_missing_policy_extra_paths_and_mutated_template_reject(self):
        current = self.sealed()
        current.pop(scope.POLICY)
        for bad in (current, {**self.sealed(), "injected.py": obj(100)}):
            with self.assertRaises(ValueError):
                self.seal_check(bad)
        with self.assertRaises(ValueError):
            self.seal_check(self.sealed(), validator=b"changed code")
        with self.assertRaises(ValueError):
            self.seal_check(self.sealed(), digest=scope.UNSEALED)


if __name__ == "__main__":
    unittest.main()
