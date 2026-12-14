"""Rejection controls for the additive native foundations source epoch."""

import copy
from hashlib import sha256
import json
import unittest
from unittest.mock import patch

if __package__:
    from . import step4_native_continuation_scope as scope
else:
    import step4_native_continuation_scope as scope


def obj(number):
    return (*scope.REGULAR, f"{number:040x}")


def commit(number):
    return f"{number:040x}"


class NativeSourceControls(unittest.TestCase):
    def setUp(self):
        self.before = {scope.GRAPH: obj(1), scope.SEMANTICS: obj(2), scope.DISPATCHER: obj(3),
                       "original.lean": obj(4), "frozen-contract.json": obj(5),
                       "generated.json": obj(6), "protected-shard.jsonl": obj(7)}
        self.ctx = {"before": self.before, "active": {"generated.json", "protected-shard.jsonl"},
                    "mutable": {"generated.json"}, "valid_classes": {
                        "LEAN_SOURCE", "RESEARCH_FIXTURE", "FROZEN_RESEARCH_DELTA", "RESEARCH_EXECUTABLE",
                        "CI_WORKFLOW", "REGISTRY", "DOCUMENTATION", "RESEARCH_RECEIPT"}}
        self.data = {p: p.encode() for p in scope.MODULES | scope.FIXTURES | scope.REQUIRED_SUPPORT}
        # These controls isolate source-tree/lineage checks. Registry binding has
        # separate positive and mutation tests below.
        guard = patch.object(scope, "check_registry", lambda added, read: None)
        guard.start(); self.addCleanup(guard.stop)
        self.data[scope.MANIFEST] = scope.preservation_manifest(self.ctx)
        self.images = {p: ("exact postimage " + p).encode() for p in scope.EDITS}
        self.authored = {**self.before, **{p: scope.row(raw) for p, raw in self.data.items()},
                         **{p: scope.row(raw) for p, raw in self.images.items()}}
        self.review = {"added": {p: list(self.authored[p]) for p in sorted(self.data)},
                       "edited": {p: {"before": list(self.before[p]), "after": list(self.authored[p])}
                                  for p in sorted(scope.EDITS)},
                       "file_classes": {p: scope.source_class(p) for p in self.data},
                       "standalone_module_roles": scope.roles()}

    def check(self, authored=None, review=None, images=None, data=None):
        return scope.check_authored(self.ctx, self.authored if authored is None else authored,
                                   self.review if review is None else review,
                                   self.images if images is None else images,
                                   (self.data if data is None else data).__getitem__)

    def test_exact_continuation_source_shape_pass(self):
        self.check()
        self.assertGreater(len(scope.MODULES), 8)
        self.assertEqual(len(scope.roles()), len(scope.MODULES))
        self.assertEqual(set(scope.roles().values()), {"STEP4_UNQUALIFIED_SOURCE_CANDIDATE"})

    def test_authored_parent_must_be_only_the_exact_merged_baseline(self):
        scope.expected_parents([scope.BASE])
        for parents in ([], ["0" * 40], [scope.BASE, commit(1)], [commit(1), scope.BASE]):
            with self.subTest(parents=parents), self.assertRaises(ValueError):
                scope.expected_parents(parents)

    def test_missing_module_fixture_or_required_support_rejects(self):
        for path in (next(iter(scope.MODULES)), next(iter(scope.FIXTURES)), scope.SELF, scope.MANIFEST):
            review = copy.deepcopy(self.review)
            review["added"].pop(path)
            review["file_classes"].pop(path)
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "inventory|reviewed unqualified roles"):
                self.check(review=review)

    def test_baseline_deletion_and_explicitly_reviewed_modification_reject(self):
        missing = dict(self.authored)
        missing.pop("original.lean")
        with self.assertRaisesRegex(ValueError, "deleted"):
            self.check(missing)
        for path in ("original.lean", "frozen-contract.json", "generated.json", "protected-shard.jsonl"):
            authored = {**self.authored, path: obj(100)}
            review = copy.deepcopy(self.review)
            review["edited"][path] = {"before": list(self.before[path]), "after": list(obj(100))}
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "unreviewed baseline"):
                self.check(authored, review)

    def test_unregistered_source_paths_and_class_promotions_reject(self):
        for path in (scope.NATIVE + "Extra.lean", scope.RESEARCH + "audit/Extra.lean",
                     scope.RESEARCH + "upstream-windows/Extra.lean", ".github/workflows/unreviewed.yml",
                     "../outside.md", scope.RESEARCH + "audit/line\nbreak.md"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                scope.source_class(path)
        self.assertEqual(scope.source_class(scope.RESEARCH + "evidence/runtime/runtime-members.jsonl"),
                         "RESEARCH_RECEIPT")
        with self.assertRaisesRegex(ValueError, "Unreviewed native support"):
            scope.source_class(scope.RESEARCH + "evidence/other.jsonl")
        review = copy.deepcopy(self.review)
        review["file_classes"][next(iter(scope.MODULES))] = "LEAN_ROOT"
        with self.assertRaisesRegex(ValueError, "class census"):
            self.check(review=review)

    def test_role_replacement_missing_role_or_admission_rejects(self):
        for kind in ("missing", "extra", "admitted"):
            review = copy.deepcopy(self.review)
            key = next(iter(review["standalone_module_roles"]))
            if kind == "missing":
                review["standalone_module_roles"].pop(key)
            elif kind == "extra":
                review["standalone_module_roles"]["Old.Module"] = scope.ROLE
            else:
                review["standalone_module_roles"][key] = "ADMITTED_SUPPLIER"
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "reviewed unqualified"):
                self.check(review=review)

    def test_new_mode_collision_and_early_seal_reject(self):
        review = copy.deepcopy(self.review)
        review["added"][scope.SELF] = ["100755", "blob", "a" * 40]
        with self.assertRaisesRegex(ValueError, "mode100644"):
            self.check(review=review)
        for path in (scope.POLICY, "original.lean"):
            review = copy.deepcopy(self.review)
            review["added"][path] = list(obj(100))
            review["file_classes"][path] = "REGISTRY"
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "inventory|reviewed unqualified roles"):
                self.check(review=review)

    def test_unlisted_addition_and_missing_or_wrong_postimage_reject(self):
        with self.assertRaisesRegex(ValueError, "added inventory"):
            self.check({**self.authored, "unexpected.md": obj(100)})
        images = dict(self.images)
        images.pop(scope.SEMANTICS)
        with self.assertRaisesRegex(ValueError, "baseline path"):
            self.check(images=images)
        images = {**self.images, scope.GRAPH: b"changed graph"}
        with self.assertRaisesRegex(ValueError, "postimage differs"):
            self.check(images=images)

    def test_recomputed_preservation_manifest_cannot_be_forged_in_review(self):
        authored = {**self.authored, scope.MANIFEST: scope.row(b"unsupported census")}
        review = copy.deepcopy(self.review)
        review["added"][scope.MANIFEST] = list(authored[scope.MANIFEST])
        with self.assertRaisesRegex(ValueError, "manifest differs"):
            self.check(authored, review)

    def test_dispatcher_requires_reviewed_predecessor_and_keeps_composition_branch(self):
        before = b'    native_round8_base = "ea9772aebc3abed9c655dfa9068ad52c26a3e3ee"\n'
        after = scope.dispatcher_postimage(before)
        self.assertLess(after.index(b"from . import step4_native_continuation_scope"), after.index(before))
        self.assertIn(b"head != native_continuation_base", after)
        self.assertIn(b"Unreviewed native continuation source marker", after)
        for bad in (b"missing predecessor", before + before, after):
            with self.subTest(before=bad), self.assertRaises(ValueError):
                scope.dispatcher_postimage(bad)


class NativeGraphControls(unittest.TestCase):
    def setUp(self):
        self.graph = {"rules": [{"id": "original", "pattern": r"\Aold\Z",
                                 "file_class": "DOCUMENTATION", "trust_zone": "AUDIT_ONLY"}],
                      "schema_version": 1}
        self.semantics = {"standalone_module_roles": {"Old.Module": "OLD_ROLE"},
                          "reachable_module_roles": {"Old.Public": "PUBLIC_ROLE"}, "schema_version": 1}
        self.classes = {p: "LEAN_SOURCE" for p in scope.MODULES}
        self.classes.update({p: "RESEARCH_FIXTURE" for p in scope.FIXTURES})

    def images(self, graph=None, semantics=None, classes=None, roles=None):
        return scope.graph_postimages(scope.encode(self.graph if graph is None else graph),
            scope.encode(self.semantics if semantics is None else semantics),
            self.classes if classes is None else classes, scope.roles() if roles is None else roles, ["old"])

    def test_only_exact_new_class_rules_and_eight_unqualified_roles_are_added(self):
        images = self.images()
        graph, semantics = json.loads(images[scope.GRAPH]), json.loads(images[scope.SEMANTICS])
        self.assertEqual(graph["rules"][-1:], self.graph["rules"])
        self.assertEqual(semantics["reachable_module_roles"], self.semantics["reachable_module_roles"])
        self.assertEqual(semantics["standalone_module_roles"], {**self.semantics["standalone_module_roles"], **scope.roles()})
        rules = scope.classification_rules(graph)
        for path in scope.MODULES:
            self.assertEqual(scope.classify(rules, path), ("LEAN_SOURCE", "AUXILIARY_FORMALIZATION"))
        for path in scope.FIXTURES:
            self.assertEqual(scope.classify(rules, path), ("RESEARCH_FIXTURE", "AUDIT_ONLY"))

    def test_rule_identity_collision_and_inherited_class_shadow_reject(self):
        graph = copy.deepcopy(self.graph)
        graph["rules"][0]["id"] = "step4_native_continuation_20261214_registry"
        with self.assertRaisesRegex(ValueError, "identity collides"):
            self.images(graph=graph)
        with self.assertRaisesRegex(ValueError, "shadows"):
            self.images(classes={**self.classes, "old": "REGISTRY"})

    def test_semantic_collision_or_promoted_new_role_reject(self):
        key = next(iter(scope.roles()))
        for field in ("standalone_module_roles", "reachable_module_roles"):
            semantics = copy.deepcopy(self.semantics)
            semantics[field][key] = "EXISTING_ROLE"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "replace or promote"):
                self.images(semantics=semantics)
        with self.assertRaisesRegex(ValueError, "replace or promote"):
            self.images(roles={**scope.roles(), key: "ADMITTED"})


class NativeSealControls(unittest.TestCase):
    def setUp(self):
        self.authored = {scope.SELF: obj(1), "original.lean": obj(2), "generated.json": obj(3),
                         "protected-shard.jsonl": obj(4), "native.lean": obj(5), "literal-fixture.lean": obj(6)}
        self.template = b"immutable reviewed source\n" + scope.pin(scope.UNSEALED)
        self.policy = b'{"exact":"reviewed native source"}\n'
        self.digest = sha256(self.policy).hexdigest()
        self.validator = self.template.replace(scope.pin(scope.UNSEALED), scope.pin(self.digest))
        self.sealed = {**self.authored, scope.SELF: scope.row(self.validator), scope.POLICY: scope.row(self.policy)}

    def check(self, current, policy=None, validator=None, mutable=None):
        def read(path):
            if path == scope.POLICY:
                return self.policy if policy is None else policy
            return self.validator if validator is None else validator
        return scope.check_sealed(self.authored, current, {"generated.json"} if mutable is None else mutable,
                                  self.template, read, self.digest)

    def test_policy_pin_only_seal_and_later_mutable_generated_change_pass(self):
        self.assertEqual(self.check(self.sealed, mutable=set()), set())
        self.assertEqual(self.check({**self.sealed, "generated.json": obj(9)}), {"generated.json"})

    def test_parent_native_fixture_and_protected_source_cannot_change(self):
        for path in ("original.lean", "native.lean", "literal-fixture.lean", "protected-shard.jsonl"):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "changed authored"):
                self.check({**self.sealed, path: obj(100)})
        with self.assertRaises(ValueError):
            self.check({**self.sealed, "generated.json": obj(9)}, mutable=set())

    def test_policy_validator_mode_and_inventory_must_match_exact_seal(self):
        with self.assertRaisesRegex(ValueError, "digest differs"):
            self.check(self.sealed, policy=b"different policy")
        with self.assertRaisesRegex(ValueError, "validator differs"):
            self.check(self.sealed, validator=b"different source")
        missing = dict(self.sealed)
        missing.pop(scope.POLICY)
        for current in (missing, {**self.sealed, "injection.py": obj(9)},
                        {**self.sealed, scope.POLICY: ("120000", "blob", "a" * 40)}):
            with self.subTest(current=current), self.assertRaises(ValueError):
                self.check(current)

    def test_exact_single_seal_generated_and_tree_identical_publication_lineage(self):
        authored, seal, generated, published = map(commit, range(1, 5))
        records = [[seal, authored], [generated, seal], [published, scope.BASE, generated]]
        result = scope.commit_sequence(authored, published, records)
        self.assertEqual([r["kind"] for r in result], ["seal", "generated", "publication"])
        scope.check_publication(self.sealed, dict(self.sealed))

    def test_missing_seal_changed_parent_extra_parent_and_repeated_publication_reject(self):
        a, s, g, p, q = map(commit, range(1, 6))
        cases = [([], a), ([[s, scope.BASE]], s), ([[s, a], [g, a]], g),
                 ([[s, a], [g, scope.BASE, s, a]], g),
                 ([[s, a], [p, "0" * 40, s]], p),
                 ([[s, a], [p, scope.BASE, s], [q, scope.BASE, p]], q)]
        for records, head in cases:
            with self.subTest(records=records), self.assertRaises(ValueError):
                scope.commit_sequence(a, head, records)

    def test_publication_cannot_change_even_a_mutable_generated_product(self):
        with self.assertRaisesRegex(ValueError, "publication changed"):
            scope.check_publication(self.sealed, {**self.sealed, "generated.json": obj(100)})


class ContinuationRegistryControls(unittest.TestCase):
    def setUp(self):
        # Synthetic rows exercise denominator and byte-identity gates; these
        # fixtures are never used as mathematical/compilation evidence.
        self.old = {"modules": [{"path": f"old/module{i}.lean", "sha256": str(i) * 64}
                                for i in range(8)],
                    "fixtures": [{"path": f"old/fixture{i}.lean", "sha256": str(i) * 64}
                                 for i in range(4)],
                    "roots": [{"name": f"Old.root{i}", "source": f"old/module{i % 8}.lean",
                               "fixture": f"old/fixture{i % 4}.lean"} for i in range(44)]}
        self.historical = scope.encode(self.old)
        self.digest = sha256(self.historical).hexdigest()
        guard = patch.object(scope, "PRESERVED_REGISTRY_SHA256", self.digest)
        guard.start(); self.addCleanup(guard.stop)
        self.module, self.fixture = sorted(scope.MODULES)[0], sorted(scope.FIXTURES)[0]
        self.raw = {scope.PRESERVED_REGISTRY: self.historical,
                    self.module: b"native module", self.fixture: b"independent consumer"}
        self.registry = {"schema": "ROUND8_NATIVE_CONTINUATION_REGISTRY_V1", "baseline": scope.BASE,
            "proof_acceptance": False, "closed_work_packages": [],
            "preserved_scope": {"source_seal": scope.BASE, "registry": scope.PRESERVED_REGISTRY,
                "registry_sha256": self.digest, "modules": 8, "fixtures": 4, "roots": 44},
            "modules": self.old["modules"] + [{"path": self.module, "sha256": sha256(self.raw[self.module]).hexdigest()}],
            "fixtures": self.old["fixtures"] + [{"path": self.fixture, "sha256": sha256(self.raw[self.fixture]).hexdigest()}],
            "roots": self.old["roots"] + [{"name": "New.root", "source": self.module, "fixture": self.fixture}]}
        self.added = {self.module: obj(1), self.fixture: obj(2), scope.REGISTRY: obj(3)}

    def check(self, data=None, raw=None):
        files = {**self.raw, scope.REGISTRY: scope.encode(self.registry if data is None else data)}
        if raw: files.update(raw)
        scope.check_registry(self.added, files.__getitem__)

    def test_preserved_scope_and_additional_hashes_pass(self):
        self.check()

    def test_historical_registry_candidate_bytes_and_root_count_reject(self):
        for path in (scope.PRESERVED_REGISTRY, self.module, self.fixture):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.check(raw={path: b"changed"})
        for key in ("modules", "fixtures", "roots"):
            data = copy.deepcopy(self.registry); data[key].pop(0)
            with self.subTest(key=key), self.assertRaises(ValueError): self.check(data)
        data = copy.deepcopy(self.registry); data["modules"][0]["sha256"] = "f" * 64
        with self.assertRaises(ValueError): self.check(data)

    def test_incomplete_added_source_census_and_admission_reject(self):
        for field, value in (("baseline", "0" * 40), ("proof_acceptance", True),
                             ("closed_work_packages", ["A04"])):
            data = copy.deepcopy(self.registry); data[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError): self.check(data)
        data = copy.deepcopy(self.registry); data["roots"].append(copy.deepcopy(data["roots"][-1]))
        with self.assertRaises(ValueError): self.check(data)
        data = copy.deepcopy(self.registry); data["fixtures"].pop()
        with self.assertRaises(ValueError): self.check(data)


if __name__ == "__main__":
    unittest.main()
