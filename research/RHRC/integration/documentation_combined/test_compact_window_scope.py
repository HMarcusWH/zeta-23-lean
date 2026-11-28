"""Adversarial controls for the compact proof successor and publication boundary."""

import copy
import json
from pathlib import Path
import re
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from ..opica_composition import cli, service
from ..opica_composition.canonical import ContractError
from . import compact_window_scope as scope


def regular(value):
    return (*scope.combined.REGULAR, value * 40)


class CompactWindowScopeTests(unittest.TestCase):
    def setUp(self):
        self.product = "research/RHRC/graph/generated/REPOSITORY_COVERAGE.json"
        self.active = {self.product}
        self.frozen = next(iter(scope.combined.historical.round6.FROZEN_PRODUCTS))
        self.proof = "Zeta23/RHReference/CompactEnergyAdapter.lean"
        self.old_policy = scope.strict_scope.POLICY
        self.toolchain = "lean-toolchain"
        self.pdf = "papers/2026-11-26/preserved-paper.pdf"
        self.base = dict.fromkeys(scope.EDITED | {
            self.product, self.frozen, self.proof, self.old_policy, self.toolchain, self.pdf}, regular("a"))
        self.current = {**self.base, **dict.fromkeys(scope.ADDED | scope.EDITED, regular("b"))}
        self.policy = {
            "schema": scope.POLICY_SCHEMA,
            "blobs": dict.fromkeys((scope.ADDED | scope.EDITED) - {scope.POLICY, scope.VALIDATOR}, "b" * 40),
            "validator_template_sha256": "c" * 64,
        }

    def check(self, current=None, policy=None, active=None):
        return scope.classify(self.base, self.current if current is None else current,
                              self.active if active is None else active,
                              self.policy if policy is None else policy)

    def test_exact_authored_candidate_and_generated_successor(self):
        result = self.check()
        self.assertEqual((len(result["added"]), len(result["edited"])), (32, 4))
        self.assertEqual(result["generated"], [])
        self.assertEqual(self.check({**self.current, self.product: regular("d")})["generated"], [self.product])

    def test_existing_proof_toolchain_archive_frozen_product_and_old_policy_are_protected(self):
        for path in (self.proof, self.toolchain, self.pdf, self.frozen, self.old_policy):
            with self.subTest(path=path), self.assertRaises(ContractError):
                self.check({**self.current, path: regular("c")})

    def test_unlisted_addition_deletion_and_mode_change_are_rejected(self):
        bad_trees = [
            {**self.current, "Zeta23/RHReference/Unreviewed.lean": regular("a")},
            {p: r for p, r in self.current.items() if p != self.proof},
            {**self.current, self.product: ("100755", "blob", "a" * 40)},
            {**self.current, next(iter(scope.MATH_ROLES)): ("120000", "blob", "b" * 40)},
        ]
        for current in bad_trees:
            with self.subTest(changes=set(current) ^ set(self.current)), self.assertRaises(ContractError):
                self.check(current)

    def test_each_sealed_authored_blob_is_enforced(self):
        for path in self.policy["blobs"]:
            with self.subTest(path=path), self.assertRaises(ContractError):
                self.check({**self.current, path: regular("d")})

    def test_policy_cannot_widen_paths_or_promote_generated_source(self):
        for mutation in (
            lambda p: p["blobs"].update({self.proof: "a" * 40}),
            lambda p: p.update({"allow_prefix": "Zeta23/"}),
            lambda p: p.update({"schema": "GENERIC_SUCCESS"}),
            lambda p: p.update({"validator_template_sha256": "not-a-digest"}),
        ):
            policy = copy.deepcopy(self.policy)
            mutation(policy)
            with self.assertRaises(ContractError):
                self.check(policy=policy)
        with self.assertRaises(ContractError):
            self.check(active=self.active | {next(iter(scope.MATH_ROLES))})

    def test_canonical_patch_has_no_authored_or_frozen_allowance(self):
        generated = {**self.current, self.product: regular("d")}
        self.assertEqual(scope.generated_delta(self.current, generated, self.active), [self.product])
        for bad in (
            {**generated, self.proof: regular("d")},
            {**generated, self.frozen: regular("d")},
            {**generated, scope.POLICY: regular("d")},
            {**generated, "new.json": regular("d")},
            {p: r for p, r in generated.items() if p != self.product},
            {**generated, self.product: ("100755", "blob", "d" * 40)},
        ):
            with self.assertRaises(ContractError):
                scope.generated_delta(self.current, bad, self.active)

    def test_file_rules_cover_exact_additions_without_matching_historical_source(self):
        rules = scope.exact_rules()
        for path in scope.ADDED:
            matches = [row for row in rules if re.fullmatch(row["pattern"], path)]
            self.assertEqual(len(matches), 1, path)
            expected = ("LEAN_SOURCE", "AUXILIARY_FORMALIZATION") if path in scope.MATH_ROLES else None
            if expected:
                self.assertEqual((matches[0]["file_class"], matches[0]["trust_zone"]), expected)
            else:
                self.assertEqual(matches[0]["trust_zone"], "AUDIT_ONLY")
        for path in (*self.base, "Zeta23/RHReference/Unreviewed.lean", "verification/compact-window/Extra.lean"):
            self.assertFalse(any(re.fullmatch(row["pattern"], path) for row in rules), path)

    def test_classification_preserves_all_inherited_roles_and_claim_fields(self):
        old_classes = {"rules": [{"id": "old", "pattern": "^Zeta23/", "file_class": "LEAN_SOURCE"}]}
        old_semantics = {"terminal_claim": "RH_OPEN", "graph_theorem_promotion": False,
                         "standalone_module_roles": {"Old.Module": "HISTORICAL"},
                         "reachable_module_roles": {"Other.Module": "FIXED"}}
        def read(_repo, *args):
            value = old_classes if args[-1].endswith(scope.CLASSES) else old_semantics
            return json.dumps(value).encode()
        with patch.object(scope, "git", side_effect=read):
            classes, semantics = scope.expected_classification(Path("unused"))
        self.assertEqual(classes["rules"][len(scope.exact_rules()):], old_classes["rules"])
        additions = {p.removesuffix(".lean").replace("/", "."): r for p, r in scope.MATH_ROLES.items()}
        self.assertEqual(semantics, {**old_semantics, "standalone_module_roles": {
            **old_semantics["standalone_module_roles"], **additions}})

    def test_compact_epoch_requires_the_authored_compact_ancestor(self):
        compact_anchor = "a850078c1bef498bac68fc39af28da6d4ef8448b"
        cases = [
            ("strict repair", True, False, "strict-integration"),
            ("strict repair without compact object", False, False, "strict-integration"),
            ("compact successor with missing policy", True, True, "compact-window"),
        ]
        for case, object_available, is_ancestor, expected in cases:
            def run(command, **_kwargs):
                if command[3] == "cat-file" and command[5] == compact_anchor + "^{commit}":
                    return SimpleNamespace(returncode=0 if object_available else 1)
                if command[3] == "merge-base" and command[5] == compact_anchor:
                    return SimpleNamespace(returncode=0 if is_ancestor else 1)
                return SimpleNamespace(returncode=0)

            with self.subTest(case=case), patch.object(cli.subprocess, "run", side_effect=run), patch.object(
                    Path, "exists", return_value=False):
                self.assertEqual(cli.documentation_epoch(Path("unused")), expected)

    def test_production_freeze_and_classification_use_the_same_policy(self):
        self.assertIn(scope.__name__, cli.classification_command({"schema": scope.SCHEMA}))
        with patch.object(cli, "documentation_epoch", return_value="compact-window"), patch.object(
                service, "worker_capability"), patch.object(scope, "validate_descendant",
                side_effect=ContractError("rejected compact source")) as actual:
            with self.assertRaisesRegex(ContractError, "rejected compact source"):
                service.freeze(scope.combined.REPO, {}, Path("unused.json"), worker=SimpleNamespace(production=True))
        actual.assert_called_once_with(scope.combined.REPO, require_clean=True)


if __name__ == "__main__":
    unittest.main()
