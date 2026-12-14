"""Rejection controls for source union, exact sealing and PR publication."""

import copy
from hashlib import sha256
import unittest

if __package__:
    from . import step4_research_composition_scope_v2 as scope
else:
    import step4_research_composition_scope_v2 as scope


def obj(number):
    return (*scope.REGULAR, f"{number:040x}")


def commit(number):
    return f"{number:040x}"


def rule(name, path, kind="DOCUMENTATION"):
    return {"id": name, "pattern": r"\A" + path + r"\Z",
            "file_class": kind, "trust_zone": "AUDIT_ONLY"}


class SourceCompositionControls(unittest.TestCase):
    def setUp(self):
        self.base = {scope.GRAPH: obj(1), scope.DISPATCHER: obj(2), scope.SEMANTICS: obj(3),
                     "original.lean": obj(4), "frozen-fixture.json": obj(5),
                     "generated.json": obj(6), "protected-shard.jsonl": obj(7)}
        self.repaired = {**self.base, scope.GRAPH: obj(10), scope.DISPATCHER: obj(11),
                         "repair.py": obj(12), "generated.json": obj(13)}
        self.research = {**self.base, scope.GRAPH: obj(20), scope.DISPATCHER: obj(21),
                         scope.SEMANTICS: obj(22), "research.lean": obj(23), "paper.md": obj(24)}
        self.joined = scope.source_union(self.base, self.repaired, self.research)
        self.images = {scope.GRAPH: b"reviewed graph", scope.DISPATCHER: b"reviewed dispatcher"}
        self.authored = {**self.joined, scope.SELF: obj(30), scope.TEST: obj(31),
                         "new-execution-v2.py": obj(32),
                         **{p: scope.row(raw) for p, raw in self.images.items()}}
        self.ctx = {"base": self.base, "repaired": self.repaired, "research": self.research,
                    "joined": self.joined, "active": {"generated.json", "protected-shard.jsonl"},
                    "mutable": {"generated.json"},
                    "valid_classes": {"REGISTRY", "DOCUMENTATION", "RESEARCH_EXECUTABLE",
                                      "CI_WORKFLOW", "LEAN_SOURCE", "LEAN_ROOT"}}
        self.authored[scope.MANIFEST] = scope.row(scope.preservation_manifest(self.ctx))
        added = {p: list(self.authored[p]) for p in self.authored.keys() - self.joined.keys()}
        self.review = {"added": added,
                       "edited": {p: {"before": list(self.joined[p]), "after": list(self.authored[p])}
                                  for p in self.joined if self.joined[p] != self.authored[p]},
                       "file_classes": {p: "REGISTRY" if p == scope.MANIFEST else "RESEARCH_EXECUTABLE"
                                        for p in added},
                       "standalone_module_roles": {}}

    def check(self, authored=None, review=None, images=None):
        return scope.check_authored(self.ctx, self.authored if authored is None else authored,
            self.review if review is None else review, self.images if images is None else images)

    def test_exact_union_preserves_unique_changes_from_each_parent(self):
        self.assertEqual(self.joined["repair.py"], self.repaired["repair.py"])
        self.assertEqual(self.joined["research.lean"], self.research["research.lean"])
        self.assertEqual(self.joined[scope.SEMANTICS], self.research[scope.SEMANTICS])
        self.assertEqual(self.joined["generated.json"], self.repaired["generated.json"])
        self.assertEqual(len(self.joined), len(self.base) + 3)
        self.assertEqual(self.check(), self.review["edited"])

    def test_parent_deletion_or_unreviewed_mathematical_collision_rejected(self):
        left, right = dict(self.repaired), dict(self.research)
        left.pop("original.lean")
        with self.assertRaisesRegex(ValueError, "deleted"):
            scope.source_union(self.base, left, right)
        right["original.lean"] = obj(99)
        left = {**self.repaired, "original.lean": obj(98)}
        with self.assertRaisesRegex(ValueError, "collision census"):
            scope.source_union(self.base, left, right)

    def test_missing_expected_conflict_is_not_silently_accepted(self):
        right = {**self.research, scope.GRAPH: self.repaired[scope.GRAPH]}
        with self.assertRaisesRegex(ValueError, "collision census"):
            scope.source_union(self.base, self.repaired, right)

    def test_identical_colliding_addition_and_new_symlink_rejected(self):
        left = {**self.repaired, "paper.md": self.research["paper.md"]}
        with self.assertRaisesRegex(ValueError, "additions collide"):
            scope.source_union(self.base, left, self.research)
        right = {**self.research, "paper.md": ("120000", "blob", "a" * 40)}
        with self.assertRaisesRegex(ValueError, "regular source"):
            scope.source_union(self.base, self.repaired, right)

    def test_wrong_parent_order_missing_parent_or_extra_parent_rejected(self):
        scope.expected_parents([scope.REPAIRED_HEAD, scope.RESEARCH])
        for parents in ([scope.RESEARCH, scope.REPAIRED_HEAD], [scope.REPAIRED_HEAD],
                        [scope.REPAIRED_HEAD, scope.COMMON],
                        [scope.REPAIRED_HEAD, scope.RESEARCH, scope.PUBLICATION_BASE]):
            with self.subTest(parents=parents), self.assertRaises(ValueError):
                scope.expected_parents(parents)

    def test_explicit_review_does_not_authorize_math_or_contract_mutation(self):
        for path in ("original.lean", "research.lean", "frozen-fixture.json", "repair.py", scope.SEMANTICS):
            authored = {**self.authored, path: obj(100)}
            review = copy.deepcopy(self.review)
            review["edited"][path] = {"before": list(self.joined[path]), "after": list(obj(100))}
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "unapproved parent"):
                self.check(authored, review)

    def test_historical_execution_adapter_is_immutable_even_if_explicitly_reviewed(self):
        path = "verification/step4-pr340/route_research.py"
        self.ctx["joined"] = {**self.joined, path: obj(90)}
        authored = {**self.authored, path: obj(91)}
        review = copy.deepcopy(self.review)
        review["edited"][path] = {"before": list(obj(90)), "after": list(obj(91))}
        with self.assertRaisesRegex(ValueError, "unapproved parent"):
            self.check(authored, review)
        review["edited"][path]["before"] = list(obj(92))
        with self.assertRaisesRegex(ValueError, "edited inventory"):
            self.check(authored, review)

    def test_source_preservation_manifest_is_recomputed_even_if_reviewed(self):
        authored = {**self.authored, scope.MANIFEST: scope.row(b"unsupported census")}
        review = copy.deepcopy(self.review)
        review["added"][scope.MANIFEST] = list(authored[scope.MANIFEST])
        with self.assertRaisesRegex(ValueError, "manifest differs"):
            self.check(authored, review)

    def test_parent_deletion_unlisted_support_and_early_policy_rejected(self):
        missing = dict(self.authored)
        missing.pop("paper.md")
        for authored in (missing, {**self.authored, "unreviewed.py": obj(100)},
                         {**self.authored, scope.POLICY: obj(101)}):
            with self.subTest(authored=list(authored)), self.assertRaises(ValueError):
                self.check(authored)

    def test_new_mathematical_source_or_role_cannot_enter_integration(self):
        review = copy.deepcopy(self.review)
        review["standalone_module_roles"] = {"New.Terminal": "PROVED"}
        with self.assertRaisesRegex(ValueError, "semantic roles"):
            self.check(review=review)
        for path, kind in (("new.lean", "RESEARCH_EXECUTABLE"), ("new-data.json", "LEAN_SOURCE")):
            review = copy.deepcopy(self.review)
            review["added"][path] = list(obj(100))
            review["file_classes"][path] = kind
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "mathematical source"):
                self.check({**self.authored, path: obj(100)}, review)

    def test_collision_preimage_postimage_and_modes_are_pinned(self):
        for part in ("before", "after"):
            review = copy.deepcopy(self.review)
            review["edited"][scope.GRAPH][part] = list(obj(100))
            with self.subTest(part=part), self.assertRaisesRegex(ValueError, "edited inventory"):
                self.check(review=review)
        authored = {**self.authored, scope.GRAPH: obj(101)}
        review = copy.deepcopy(self.review)
        review["edited"][scope.GRAPH]["after"] = list(obj(101))
        with self.assertRaisesRegex(ValueError, "postimage differs"):
            self.check(authored, review)
        with self.assertRaisesRegex(ValueError, "postimage census"):
            self.check(images={scope.GRAPH: b"only one"})
        authored = {**self.authored, "new-execution-v2.py": ("100755", "blob", "a" * 40)}
        review = copy.deepcopy(self.review)
        review["added"]["new-execution-v2.py"] = list(authored["new-execution-v2.py"])
        with self.assertRaisesRegex(ValueError, "support mode"):
            self.check(authored, review)

    def test_dispatcher_prioritizes_v2_then_v1_then_repair(self):
        before = f'    repair_v2_base = "{scope.COMMON}"\n'.encode()
        after = scope.dispatcher_postimage(before)
        v2 = after.index(b"from . import step4_research_composition_scope_v2\n")
        v1 = after.index(b"from . import step4_research_composition_scope\n")
        self.assertLess(v2, v1)
        self.assertLess(v1, after.index(before))
        self.assertIn(b"Unreviewed research composition V2 marker", after)
        for bad in (b"wrong predecessor", before + before, after):
            with self.subTest(before=bad), self.assertRaises(ValueError):
                scope.dispatcher_postimage(bad)


class ClassificationControls(unittest.TestCase):
    def setUp(self):
        self.base = {"schema_version": 1, "rules": [rule("base", "old")],
                     "unknown_class": "UNKNOWN"}
        self.left = {**self.base, "rules": [rule("repair", "repair")] + self.base["rules"]}
        self.right = {**self.base, "rules": [rule("research", "research")] + self.base["rules"]}

    def merge(self, base=None, left=None, right=None):
        return scope.graph_union(*(scope.encode(x) for x in (
            self.base if base is None else base, self.left if left is None else left,
            self.right if right is None else right)))

    def test_distinct_rules_union_preserves_each_parent_precedence(self):
        joined = self.merge()
        self.assertEqual([r["id"] for r in joined["rules"]], ["repair", "research", "base"])
        scope.check_parent_classification(joined, self.left, ["old", "repair"])
        scope.check_parent_classification(joined, self.right, ["old", "research"])

    def test_inherited_rewrite_and_colliding_rule_identity_rejected(self):
        changed = copy.deepcopy(self.left)
        changed["rules"][-1]["file_class"] = "REGISTRY"
        with self.assertRaisesRegex(ValueError, "historical classification"):
            self.merge(left=changed)
        changed = copy.deepcopy(self.right)
        changed["rules"][0]["id"] = "repair"
        with self.assertRaisesRegex(ValueError, "rule collision"):
            self.merge(right=changed)

    def test_metadata_change_or_rule_that_shadows_other_parent_rejected(self):
        changed = {**self.right, "schema_version": 2}
        with self.assertRaisesRegex(ValueError, "metadata"):
            self.merge(right=changed)
        left = {**self.left, "rules": [rule("repair", "research", "REGISTRY")] + self.base["rules"]}
        joined = self.merge(left=left)
        with self.assertRaisesRegex(ValueError, "shadows"):
            scope.check_parent_classification(joined, self.right, ["research"])


class SealingAndPublicationControls(unittest.TestCase):
    def setUp(self):
        self.authored = {scope.SELF: obj(1), "original.lean": obj(2),
                         "generated.json": obj(3), "protected-shard.jsonl": obj(4)}
        self.template = b"reviewed source\n" + scope.pin(scope.UNSEALED)
        self.policy = b'{"exact":"reviewed"}\n'
        self.digest = sha256(self.policy).hexdigest()
        self.validator = self.template.replace(scope.pin(scope.UNSEALED), scope.pin(self.digest))
        self.sealed = {**self.authored, scope.SELF: scope.row(self.validator), scope.POLICY: scope.row(self.policy)}

    def check(self, current, policy=None, validator=None, digest=None, mutable=None):
        def read(path):
            if path == scope.POLICY:
                return self.policy if policy is None else policy
            return self.validator if validator is None else validator
        return scope.check_sealed(self.authored, current,
            {"generated.json"} if mutable is None else mutable, self.template, read,
            self.digest if digest is None else digest)

    def test_exact_seal_and_mutable_generated_child_pass(self):
        self.assertEqual(self.check(self.sealed, mutable=set()), set())
        self.assertEqual(self.check({**self.sealed, "generated.json": obj(8)}), {"generated.json"})

    def test_missing_policy_changed_policy_validator_or_protected_source_reject(self):
        missing = dict(self.sealed)
        missing.pop(scope.POLICY)
        for current in (missing, {**self.sealed, "injected.py": obj(8)},
                        {**self.sealed, "original.lean": obj(9)},
                        {**self.sealed, "protected-shard.jsonl": obj(10)}):
            with self.subTest(current=current), self.assertRaises(ValueError):
                self.check(current)
        with self.assertRaisesRegex(ValueError, "digest differs"):
            self.check(self.sealed, policy=b"different policy")
        with self.assertRaisesRegex(ValueError, "validator differs"):
            self.check(self.sealed, validator=b"different validator")
        with self.assertRaisesRegex(ValueError, "Unsealed"):
            self.check(self.sealed, digest=scope.UNSEALED)

    def test_seal_cannot_also_regenerate_products(self):
        with self.assertRaisesRegex(ValueError, "changed source or a protected"):
            self.check({**self.sealed, "generated.json": obj(8)}, mutable=set())

    def test_full_lineage_preserves_history_and_two_exact_publications(self):
        a, s, g, p, m = map(commit, range(1, 6))
        records = [[s, a], [g, s], [p, scope.REPAIRED_HEAD, g], [m, scope.PUBLICATION_BASE, p]]
        result = scope.commit_sequence(a, m, records)
        self.assertEqual([r["kind"] for r in result],
                         ["seal", "generated", "publication-pr340", "publication-main"])
        scope.check_publication(self.sealed, dict(self.sealed))

    def test_no_seal_wrong_generated_parent_or_squashed_history_reject(self):
        a, s, g = map(commit, range(1, 4))
        for records in ([], [[s, scope.REPAIRED_HEAD]], [[s, a, scope.RESEARCH]],
                        [[s, a], [g, a]], [[s, a], [s, s]], [[s, a], [a, s]]):
            with self.subTest(records=records), self.assertRaises(ValueError):
                scope.commit_sequence(a, g, records)

    def test_unreviewed_publication_parent_order_or_repetition_reject(self):
        a, s, p, m = map(commit, range(1, 5))
        for tail in ([[p, scope.PUBLICATION_BASE, s]], [[p, s, scope.REPAIRED_HEAD]],
                     [[p, scope.RESEARCH, s]], [[p, scope.REPAIRED_HEAD, s, scope.RESEARCH]],
                     [[p, scope.REPAIRED_HEAD, s], [m, scope.REPAIRED_HEAD, p]]):
            with self.subTest(tail=tail), self.assertRaises(ValueError):
                scope.commit_sequence(a, tail[-1][0], [[s, a]] + tail)

    def test_publication_cannot_hide_source_or_generated_changes(self):
        for path in ("original.lean", "generated.json", scope.SELF):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "candidate tree"):
                scope.check_publication(self.sealed, {**self.sealed, path: obj(100)})


if __name__ == "__main__":
    unittest.main()
