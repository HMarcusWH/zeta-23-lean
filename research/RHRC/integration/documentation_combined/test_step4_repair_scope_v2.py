"""Adversarial controls for the versioned third-pass source and seal boundary."""

import copy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import unittest
from unittest import mock

from . import step4_repair_scope_v2 as scope


def row(n):
    return ("100644", "blob", f"{n:040x}")


class RepairSuccessorControls(unittest.TestCase):
    def setUp(self):
        self.before = {
            scope.DISPATCHER: row(1), "runner.py": row(2), "frozen.lean": row(3),
            "mutable.json": row(4), "protected.json": row(5),
            scope.predecessor.SELF: row(6), scope.predecessor.POLICY: row(7),
        }
        self.authored = {
            **self.before, scope.DISPATCHER: row(8), "runner.py": row(9),
            scope.SELF: row(10), "tests.py": row(11),
        }
        self.review = {
            "added": {p: list(self.authored[p]) for p in (scope.SELF, "tests.py")},
            "edited": {p: {"before": list(self.before[p]), "after": list(self.authored[p])}
                       for p in (scope.DISPATCHER, "runner.py")},
            "file_classes": {scope.SELF: "RESEARCH_EXECUTABLE", "tests.py": "RESEARCH_EXECUTABLE"},
            "standalone_module_roles": {},
        }
        self.template = b"# reviewed validator\n" + scope.pin(scope.UNSEALED)
        self.policy = b'{"reviewed":"source only","proof_acceptance":false}\n'
        self.digest = sha256(self.policy).hexdigest()
        self.validator = self.template.replace(scope.pin(scope.UNSEALED), scope.pin(self.digest))
        self.sealed = {**self.authored, scope.SELF: row(12), scope.POLICY: row(13)}

    def read(self, path):
        return {scope.SELF: self.validator, scope.POLICY: self.policy}[path]

    def check_review(self, authored=None, review=None):
        return scope.review_delta(
            self.before, self.authored if authored is None else authored,
            {"frozen.lean"} | scope.historical_paths(self.before),
            {"mutable.json", "protected.json"}, self.review if review is None else review,
            {"RESEARCH_EXECUTABLE", "LEAN_SOURCE"},
        )

    def check_seal(self, current=None, read=None, template=None, digest=None):
        return scope.check_sealed(
            self.authored, self.sealed if current is None else current, {"mutable.json"},
            self.template if template is None else template, self.read if read is None else read,
            self.digest if digest is None else digest,
        )

    def test_exact_review_and_source_only_seal(self):
        self.assertEqual(self.check_review(), self.review)
        self.assertEqual(self.check_seal(), set())
        self.assertEqual(self.check_seal({**self.sealed, "mutable.json": row(100)}), {"mutable.json"})

    def test_unreviewed_bytes_paths_and_preimage_reject(self):
        for path in ("runner.py", "tests.py", scope.SELF):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.check_review({**self.authored, path: row(100)})
        with self.assertRaises(ValueError):
            self.check_review({**self.authored, "extra.py": row(100)})
        altered = copy.deepcopy(self.review)
        altered["edited"]["runner.py"]["before"] = list(row(100))
        with self.assertRaises(ValueError):
            self.check_review(review=altered)

    def test_review_cannot_authorize_old_seals_fixtures_or_generated_edits(self):
        for path in (scope.predecessor.SELF, scope.predecessor.POLICY, "frozen.lean",
                     "mutable.json", "protected.json"):
            altered = copy.deepcopy(self.review)
            altered["edited"][path] = {"before": list(self.before[path]), "after": list(row(100))}
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.check_review({**self.authored, path: row(100)}, altered)

    def test_historical_overlay_and_authority_inventory_is_protected(self):
        paths = {
            scope.predecessor.SELF, scope.predecessor.POLICY,
            scope.PREFIX + "STEP4_R3_SUCCESSOR_SCOPE.json",
            scope.COMPATIBILITY + "seed-height-manifest.json",
            scope.COMPATIBILITY + "evidence/seed-height-preimage.lean.txt",
            "lean-toolchain", "lake-manifest.json", "AGENTS.md",
        }
        rows = {path: row(1) for path in paths | {scope.DISPATCHER, scope.COMPATIBILITY + "rellich.py"}}
        self.assertEqual(scope.historical_paths(rows), paths)

    def test_deletion_premature_seal_and_malformed_review_reject(self):
        authored = dict(self.authored)
        del authored["frozen.lean"]
        for invalid in (authored, {**self.authored, scope.POLICY: row(100)}):
            with self.assertRaises(ValueError):
                self.check_review(invalid)
        for invalid in ({}, [], {**self.review, "proof_acceptance": True}):
            with self.assertRaises(ValueError):
                self.check_review(review=invalid)

    def test_missing_unknown_or_excess_classification_reject(self):
        for mutate in (
            lambda r: r["file_classes"].pop("tests.py"),
            lambda r: r["file_classes"].update({"tests.py": "UNKNOWN"}),
            lambda r: r["file_classes"].update({"untracked.py": "RESEARCH_EXECUTABLE"}),
            lambda r: r["standalone_module_roles"].update({"Unreviewed": scope.ROLE}),
        ):
            altered = copy.deepcopy(self.review)
            mutate(altered)
            with self.assertRaises(ValueError):
                self.check_review(review=altered)

    def test_even_reviewed_symlink_and_executable_mode_reject(self):
        for mode in ("120000", "100755"):
            authored = {**self.authored, "tests.py": (mode, "blob", "a" * 40)}
            review = copy.deepcopy(self.review)
            review["added"]["tests.py"] = list(authored["tests.py"])
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                self.check_review(authored, review)

    def test_authored_commit_requires_the_exact_single_predecessor(self):
        for parent in ("f" * 40, scope.BASE + " " + "f" * 40, ""):
            with self.subTest(parent=parent), mock.patch.object(scope, "value", return_value=parent), \
                 self.assertRaisesRegex(ValueError, "directly preserve"):
                scope.policy_for(Path("unused"), "a" * 40, self.review, self.before,
                                 {"frozen.lean"}, {"mutable.json", "protected.json"},
                                 {"RESEARCH_EXECUTABLE", "LEAN_SOURCE"})

    def test_predecessor_identity_and_acceptance_promotion_reject(self):
        valid = {
            "checked_commit": scope.BASE, "checked_tree": scope.BASE_TREE,
            "path_policy": scope.BASE_POLICY, "repair_source_epoch": scope.predecessor.SCHEMA,
            "proof_acceptance": False, "step4_proof_acceptance": False,
            "independent_approval": False, "canonical_admission": False,
        }
        for key, bad in (("checked_commit", "f" * 40), ("checked_tree", "f" * 40),
                         ("path_policy", "f" * 64), ("repair_source_epoch", scope.SCHEMA),
                         ("proof_acceptance", True), ("step4_proof_acceptance", True),
                         ("independent_approval", True), ("canonical_admission", True)):
            with self.subTest(key=key), \
                 mock.patch.object(scope.predecessor, "inspect", return_value={**valid, key: bad}), \
                 self.assertRaisesRegex(ValueError, "predecessor identity or scientific disposition"):
                scope.context(Path("unused"))

    def test_seal_cannot_change_authored_source_or_protected_shard(self):
        for path in ("protected.json", "runner.py", "tests.py", scope.DISPATCHER,
                     scope.predecessor.SELF, scope.predecessor.POLICY):
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.check_seal({**self.sealed, path: row(100)})
        with self.assertRaises(ValueError):
            self.check_seal({**self.sealed, "mutable.json": ("120000", "blob", "a" * 40)})

    def test_missing_seal_extra_path_or_mode_reject(self):
        missing = dict(self.sealed)
        del missing[scope.POLICY]
        for invalid in (missing, {**self.sealed, "extra.py": row(100)},
                        {**self.sealed, scope.POLICY: ("120000", "blob", "a" * 40)}):
            with self.assertRaises(ValueError):
                self.check_seal(invalid)

    def test_forged_policy_or_validator_bytes_and_unsealed_digest_reject(self):
        for changed in (scope.POLICY, scope.SELF):
            with self.subTest(path=changed), self.assertRaises(ValueError):
                self.check_seal(read=lambda p: b"forged" if p == changed else self.read(p))
        for digest in (scope.UNSEALED, "z" * 64, "f" * 63, 1):
            with self.subTest(digest=digest), self.assertRaises(ValueError):
                self.check_seal(digest=digest)
        with self.assertRaises(ValueError):
            self.check_seal(template=self.template + scope.pin(scope.UNSEALED))

    def lineage(self, trees, *, parents=None):
        authored, seal, generated, final = (str(n) * 40 for n in range(1, 5))
        commits = [seal, generated, final][:len(trees)]
        records = parents if parents is not None else [
            [commit, authored if index == 0 else commits[index - 1]]
            for index, commit in enumerate(commits)
        ]
        with mock.patch.object(scope, "value", return_value="\n".join(" ".join(row) for row in records)), \
             mock.patch.object(scope, "tree", side_effect=lambda repo, commit: dict(zip(commits, trees))[commit]), \
             mock.patch.object(scope, "blob", side_effect=lambda repo, rows, path: self.read(path)):
            return scope.check_lineage(Path("unused"), authored, commits[-1], self.authored,
                                       {"mutable.json"}, self.template, self.digest)

    def test_seal_only_then_generated_only_lineage(self):
        self.assertEqual(self.lineage([self.sealed]), ("2" * 40, []))
        self.assertEqual(self.lineage([self.sealed, {**self.sealed, "mutable.json": row(100)}]),
                         ("2" * 40, ["3" * 40]))

    def test_first_seal_cannot_include_generated_changes(self):
        with self.assertRaises(ValueError):
            self.lineage([{**self.sealed, "mutable.json": row(100)}])

    def test_reverted_intermediate_source_edit_still_rejects(self):
        with self.assertRaises(ValueError):
            self.lineage([self.sealed, {**self.sealed, "runner.py": row(100)}, self.sealed])

    def test_unsealed_empty_divergent_or_merge_history_rejects(self):
        authored, seal, generated, unrelated = (str(n) * 40 for n in range(1, 5))
        for records in ([], [[seal, unrelated]], [[seal, authored, unrelated]],
                        [[seal, authored], [generated, unrelated]],
                        [[seal, authored], [seal, seal]]):
            with self.subTest(records=records), self.assertRaises(ValueError):
                scope.commit_sequence(authored, generated, records)


class RepairSuccessorRoutingControls(unittest.TestCase):
    def test_dispatcher_requires_exact_predecessor_and_one_transition(self):
        marker = b'    repair_base = "d50f2d2131e7ea8579773dffb3b2b1ada46a4101"\n'
        postimage = scope.dispatcher_postimage(marker)
        self.assertIn(b"head != repair_v2_base and composition_ancestor(repair_v2_base)", postimage)
        self.assertLess(postimage.index(b"from . import step4_repair_scope_v2"), postimage.index(marker))
        for bad in (b"wrong predecessor", marker + marker, postimage):
            with self.assertRaises(ValueError):
                scope.dispatcher_postimage(bad)

    def route(self, head, *, descendant=True, marker=False):
        ancestor = lambda args, **kwargs: subprocess.CompletedProcess(args, 0 if descendant else 1)
        rows = {scope.POLICY: row(1)} if marker else {}
        return mock.patch.multiple(scope.integrated.combined,
                                   unlinked=mock.Mock(return_value=Path("unused")),
                                   value=mock.Mock(return_value=head)), \
            mock.patch("subprocess.run", side_effect=ancestor), \
            mock.patch.object(scope.integrated, "tree", return_value=rows)

    def test_descendant_with_removed_seal_cannot_fall_back_to_v1(self):
        bindings, ancestry, rows = self.route("f" * 40)
        with bindings, ancestry, rows, \
             mock.patch.object(scope, "inspect", side_effect=ValueError("Missing qualification repair seal")) as current, \
             mock.patch.object(scope.predecessor, "inspect") as historical:
            with self.assertRaisesRegex(ValueError, "Missing qualification repair seal"):
                scope.integrated._inspect_committed_tree(Path("unused"))
            current.assert_called_once()
            historical.assert_not_called()

    def test_immutable_base_keeps_its_historical_v1_authority(self):
        bindings, ancestry, rows = self.route(scope.BASE)
        with bindings, ancestry, rows, \
             mock.patch.object(scope, "inspect") as current, \
             mock.patch.object(scope.predecessor, "inspect", return_value={"epoch": "V1"}) as historical:
            self.assertEqual(scope.integrated._inspect_committed_tree(Path("unused")), {"epoch": "V1"})
            historical.assert_called_once()
            current.assert_not_called()

    def test_marker_without_authenticated_ancestry_rejects(self):
        bindings, ancestry, rows = self.route("f" * 40, descendant=False, marker=True)
        with bindings, ancestry, rows, \
             mock.patch.object(scope, "inspect") as current, \
             mock.patch.object(scope.predecessor, "inspect") as historical:
            with self.assertRaisesRegex(ValueError, "Unreviewed qualification repair V2 marker"):
                scope.integrated._inspect_committed_tree(Path("unused"))
            current.assert_not_called()
            historical.assert_not_called()

    def test_graph_classification_registers_only_exact_new_paths(self):
        before_classes = {"rules": [{"id": "historical", "pattern": "old"}]}
        before_semantics = {"standalone_module_roles": {}, "reachable_module_roles": {}}
        encode = lambda x: (json.dumps(x, ensure_ascii=False, indent=2) + "\n").encode()
        classes = {scope.SELF: "RESEARCH_EXECUTABLE", "proof.lean": "LEAN_SOURCE"}
        roles = {"proof": scope.ROLE}
        result = scope.graph_postimages(encode(before_classes), encode(before_semantics), classes, roles)
        rules = json.loads(result[scope.integrated.CLASSES])["rules"]
        registered = {kind: [r for r in rules if r.get("file_class") == kind]
                      for kind in ("RESEARCH_EXECUTABLE", "REGISTRY", "LEAN_SOURCE")}
        import re
        for kind, path in (("RESEARCH_EXECUTABLE", scope.SELF), ("REGISTRY", scope.POLICY),
                           ("LEAN_SOURCE", "proof.lean")):
            self.assertEqual(len(registered[kind]), 1)
            self.assertIsNotNone(re.fullmatch(registered[kind][0]["pattern"], path))
            self.assertIsNone(re.fullmatch(registered[kind][0]["pattern"], path + ".injected"))
        self.assertEqual(rules[-1], before_classes["rules"][0])
        self.assertEqual(json.loads(result[scope.integrated.SEMANTICS])["standalone_module_roles"], roles)

    def test_graph_cannot_replace_historical_role_or_repeat_registration(self):
        encode = lambda x: (json.dumps(x, ensure_ascii=False, indent=2) + "\n").encode()
        classes = encode({"rules": []})
        semantics = encode({"standalone_module_roles": {"proof": scope.ROLE}, "reachable_module_roles": {}})
        with self.assertRaises(ValueError):
            scope.graph_postimages(classes, semantics, {"proof.lean": "LEAN_SOURCE"}, {"proof": scope.ROLE})
        semantics = encode({"standalone_module_roles": {}, "reachable_module_roles": {}})
        images = scope.graph_postimages(classes, semantics, {scope.SELF: "RESEARCH_EXECUTABLE"}, {})
        with self.assertRaises(ValueError):
            scope.graph_postimages(images[scope.integrated.CLASSES], semantics,
                                  {scope.SELF: "RESEARCH_EXECUTABLE"}, {})


if __name__ == "__main__":
    unittest.main()
