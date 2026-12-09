"""Verify the Step 4 source seal without requiring one particular checkout."""

from copy import deepcopy
from hashlib import sha256
import unittest

from ..opica_composition.canonical import ContractError, canonical_bytes, load_bytes, load_native_evidence
from . import step4_scope as scope


def row(digit, mode="100644"):
    return mode, "blob", digit * 40


class Step4ScopeTests(unittest.TestCase):
    def setUp(self):
        self.refresh = "research/RHRC/graph/generated/coverage.json"
        self.shard = "research/RHRC/graph/compiler/registered_dependencies/shard.jsonl"
        self.frozen = "research/RHRC/graph/generated/frozen.json"
        self.frame = scope.DISPATCHER
        self.candidate = "Zeta23/Step4Compression/Native/Historical000.lean"
        self.challenge = "verification/step4-pr333/expected/Expected.lean"
        self.base = dict.fromkeys((self.refresh, self.shard, self.frozen, self.frame, "lakefile.toml"), row("1"))
        self.stack = {
            **self.base,
            **{f"Zeta23/Step4Compression/Native/Historical{i:03d}.lean": row("2") for i in range(266)},
            self.challenge: row("3"),
        }
        self.authored = {**self.stack, scope.SELF: row("4"), self.frame: row("5"), self.candidate: row("6")}
        self.active = {self.refresh, self.shard}
        self.protected = {self.shard}
        self.reviewed = {"added": [scope.SELF], "edited": [self.candidate, self.frame]}
        self.authored_commit = "a" * 40
        self.authored_tree = "b" * 40
        self.policy = self.make_policy()
        self.digest = sha256(canonical_bytes(self.policy) + b"\n").hexdigest()
        self.template = b"before\n" + scope._pin_line(scope.UNSEALED) + b"after\n"
        self.validator = self.template.replace(scope._pin_line(scope.UNSEALED), scope._pin_line(self.digest))
        self.current = {**self.authored, scope.SELF: row("7"), scope.POLICY: row("8")}

    def make_policy(self, reviewed=None, authored=None):
        return scope.make_policy(
            self.base, self.stack, authored if authored is not None else self.authored, self.active,
            reviewed if reviewed is not None else self.reviewed, self.authored_commit, self.authored_tree,
        )

    def classify(self, *, current=None, policy=None, validator=None, digest=None, authored_tree=None):
        return scope.classify(
            self.base, self.stack, self.authored, current if current is not None else self.current,
            self.active, self.protected, policy if policy is not None else self.policy,
            authored_commit=self.authored_commit,
            authored_tree=authored_tree if authored_tree is not None else self.authored_tree,
            template=self.template, validator=validator if validator is not None else self.validator,
            policy_digest=digest if digest is not None else self.digest,
        )

    def test_exact_delta_and_independent_generated_continuation(self):
        self.assertEqual(self.policy, self.make_policy({"added": [scope.SELF], "edited": self.reviewed["edited"][::-1]}))
        self.assertEqual(len(self.policy["main_to_authored"]["added"]), 268)
        self.assertEqual(self.policy["main_to_authored"]["added"][self.candidate], list(row("6")))
        self.assertEqual(self.classify(), [])
        self.current[self.refresh] = row("9")
        self.assertEqual(self.classify(), [self.refresh])

    def test_requires_exact_reviewed_path_list(self):
        for review in (
            {"added": [], "edited": self.reviewed["edited"]},
            {"added": [scope.SELF, scope.SELF], "edited": self.reviewed["edited"]},
            {"added": [scope.SELF], "edited": [self.frame]},
            {"added": [scope.SELF, "unrelated"], "edited": self.reviewed["edited"]},
        ):
            with self.subTest(review=review), self.assertRaisesRegex(ContractError, "path list"):
                self.make_policy(review)

    def test_rejects_protected_source_and_authored_generated_paths(self):
        for path in (self.refresh, "lakefile.toml", self.challenge, "Zeta23.lean",
                     "verification/step4-pr333/CONTRACTS.json", "other/Proof.lean"):
            with self.subTest(path=path), self.assertRaisesRegex(ContractError, "outside reviewed scope"):
                self.make_policy(authored={**self.authored, path: row("9")})

    def test_only_the_reviewed_expected_blobs_can_replace_frozen_statements(self):
        baseline = self.stack.pop(self.challenge)
        authored = self.authored.copy()
        del authored[self.challenge]
        for path, blob in scope.REVIEWED_EXPECTED_REPAIRS.items():
            with self.subTest(path=path):
                stack = {**self.stack, path: baseline}
                reviewed = {"added": [scope.SELF], "edited": [*self.reviewed["edited"], path]}
                policy = scope.make_policy(
                    self.base, stack, {**authored, path: (*scope.REGULAR, blob)}, self.active,
                    reviewed, self.authored_commit, self.authored_tree,
                )
                self.assertEqual(policy["stack_to_authored"]["edited"][path][2], blob)
                with self.assertRaisesRegex(ContractError, "outside reviewed scope"):
                    scope.make_policy(
                        self.base, stack, {**authored, path: row("9")}, self.active,
                        reviewed, self.authored_commit, self.authored_tree,
                    )

    def test_rejects_mode_changes_when_authoring_or_refreshing(self):
        with self.assertRaisesRegex(ContractError, "source type or mode"):
            self.make_policy(authored={**self.authored, self.candidate: row("6", "100755")})
        with self.assertRaisesRegex(ContractError, "protected generated"):
            self.classify(current={**self.current, self.refresh: row("9", "100755")})

    def test_rejects_post_seal_new_paths_deletions_or_evidence_mutations(self):
        for path in (scope.POLICY, self.candidate, self.refresh):
            removed = dict(self.current)
            del removed[path]
            with self.subTest(path=path), self.assertRaisesRegex(ContractError, "inventory"):
                self.classify(current=removed)
        with self.assertRaisesRegex(ContractError, "inventory"):
            self.classify(current={**self.current, "verification/step4-pr333/extra.py": row("9")})
        for path in (self.frame, self.candidate, self.shard, self.frozen, self.challenge):
            with self.subTest(path=path), self.assertRaisesRegex(ContractError, "Unsealed Step 4 source"):
                self.classify(current={**self.current, path: row("9")})

    def test_rejects_forged_policy_or_validator(self):
        for field in ("main_to_authored", "stack_to_authored"):
            spoof = deepcopy(self.policy)
            spoof[field]["edited"].clear()
            with self.subTest(field=field), self.assertRaisesRegex(ContractError, "reviewed path/blob"):
                self.classify(policy=spoof)
        with self.assertRaisesRegex(ContractError, "reviewed path/blob"):
            self.classify(authored_tree="0" * 40)
        with self.assertRaisesRegex(ContractError, "unsealed"):
            self.classify(digest=scope.UNSEALED)
        with self.assertRaisesRegex(ContractError, "reviewed template"):
            self.classify(validator=self.validator + b"# unapproved change\n")

    def test_native_receipt_uses_its_separate_bounded_codec(self):
        data = b'{"schema":"OPICA4_CURRENT_SOURCE_MATH_GATE_V1","native":[' + b"0," * 100_002 + b"0]}"
        with self.assertRaisesRegex(ContractError, "JSON structural budget exceeded"):
            load_bytes(data)
        self.assertEqual(len(load_native_evidence(data)["native"]), 100_003)
        with self.assertRaisesRegex(ContractError, "duplicate native JSON key"):
            load_native_evidence(b'{"schema":"OPICA4","schema":"spoof"}')
        with self.assertRaisesRegex(ContractError, "native evidence structural budget exceeded"):
            load_native_evidence(b"[" * 65 + b"0" + b"]" * 65)

    def test_supplemental_additions_require_the_exact_reviewed_blob(self):
        self.assertEqual(len(scope.REVIEWED_SUPPLEMENTAL_ADDITIONS), 93)
        for path, blob in scope.REVIEWED_SUPPLEMENTAL_ADDITIONS.items():
            with self.subTest(path=path):
                self.assertTrue(scope._approved_namespace(path, blob, added=True))
                self.assertFalse(scope._approved_namespace(path, "0" * 40, added=True))
                self.assertFalse(scope._approved_namespace(path, blob, added=False))
                authored = {**self.authored, path: (*scope.REGULAR, blob)}
                reviewed = {"added": [scope.SELF, path], "edited": self.reviewed["edited"]}
                policy = self.make_policy(reviewed, authored)
                self.assertEqual(policy["stack_to_authored"]["added"][path][2], blob)
                with self.assertRaisesRegex(ContractError, "outside reviewed scope"):
                    self.make_policy(reviewed, {**authored, path: row("0")})
                with self.assertRaisesRegex(ContractError, "source type or mode"):
                    self.make_policy(reviewed, {**authored, path: ("100755", "blob", blob)})

    def test_supplemental_allowance_does_not_expand_any_namespace(self):
        for path in (
            "research/step4-s34plus-20261209/unreviewed.json",
            "verification/s4-m48-generic/unreviewed.lean",
            "verification/s4-s34plus-integration/unreviewed.py",
            ".github/workflows/s4-unreviewed.yml",
            *scope.FROZEN_VERIFICATION,
        ):
            with self.subTest(path=path):
                self.assertFalse(scope._approved_namespace(path, "0" * 40, added=True))
                self.assertFalse(scope._approved_namespace(path, "0" * 40, added=False))

    def test_seal_binds_supplemental_path_and_rejects_later_mutation(self):
        path, blob = next(iter(scope.REVIEWED_SUPPLEMENTAL_ADDITIONS.items()))
        self.authored[path] = (*scope.REGULAR, blob)
        self.reviewed["added"].append(path)
        self.policy = self.make_policy()
        self.digest = sha256(canonical_bytes(self.policy) + b"\n").hexdigest()
        self.validator = self.template.replace(scope._pin_line(scope.UNSEALED), scope._pin_line(self.digest))
        self.current[path] = (*scope.REGULAR, blob)
        self.assertEqual(self.classify(), [])
        with self.assertRaisesRegex(ContractError, "Unsealed Step 4 source"):
            self.classify(current={**self.current, path: row("0")})


if __name__ == "__main__":
    unittest.main()
