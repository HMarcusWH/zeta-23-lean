"""Mutation controls for fresh exact-head canonical-child supplemental runs."""

import copy
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import supplemental_execution as execution


class CanonicalSupplementalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repo = execution.frozen.REPO
        cls.campaign = execution.full_campaign(cls.repo)
        _, cls.active, _ = execution.source.baseline(cls.repo)
        cls.marker = execution.frozen.ACTIVATION.read_bytes()

    def view(self, repair=None):
        repair = execution.repair if repair is None else repair
        head, previous = "1" * 40, "2" * 40
        policy = {
            "schema": execution.source.SCHEMA, "status": "PASS_SOURCE_SCOPE_ONLY",
            "path_policy": "3" * 64, "step4_source_epoch": "RHRC_STEP4_SUCCESSOR_SOURCE_SCOPE_V1",
            "step4_predecessor": "4" * 40, "step4_stack": "5" * 40,
            "repair_source_epoch": repair.SCHEMA,
            "repair_predecessor": repair.BASE,
            "repair_predecessor_path_policy": repair.BASE_POLICY,
            "repair_authored": "6" * 40, "canonical_product_count": 77,
            "preserved_matching_registered_shards": 16,
            **dict.fromkeys(execution.FALSE_FIELDS, False),
            **dict.fromkeys(("RH", "C1", "Step4"), "OPEN"),
        }
        before = {path: (*execution.REGULAR, "7" * 40) for path in self.active}
        before[execution.MARKER] = (*execution.REGULAR, execution.git_blob(self.marker))
        before["proof.lean"] = (*execution.REGULAR, "8" * 40)
        current = before.copy()
        product = sorted(self.active - execution.source.REGISTERED_SHARDS)[0]
        current[product] = (*execution.REGULAR, "9" * 40)
        return {
            "head": head, "previous": previous, "tree": "a" * 40, "previous_tree": "b" * 40,
            "parents": [previous], "previous_ancestor": True, "reviewed_ancestor": True,
            "active": self.active, "before": before, "current": current, "marker": self.marker,
            "current_report": {**policy, "checked_commit": head, "checked_tree": "a" * 40},
            "previous_report": {**policy, "checked_commit": previous, "checked_tree": "b" * 40},
        }

    def check(self, view=None, campaign=None):
        return execution.canonical_plan(self.view() if view is None else view,
                                        self.campaign if campaign is None else campaign)

    def test_exact_frozen_registry_union_has_59_scopes_and_174_roots(self):
        self.assertEqual(len(self.campaign["routes"]), 59)
        self.assertEqual(self.campaign["root_count"], 174)
        r2 = set(execution.frozen.probes.SCOPE_COUNTS)
        self.assertEqual(len(r2), 15)
        self.assertTrue(r2 <= self.campaign["routes"].keys())
        self.assertTrue(all(self.campaign["digests"][name] == execution.frozen.R2_SUCCESSOR_SHA256
                            for name in r2))
        self.assertEqual(self.campaign["routes"]["r3-s3-actual7"], "DELIVERED_S3_ACTUAL7")

    def test_canonical_child_schedules_fresh_proofs_at_its_own_head(self):
        view = self.view()
        plan = self.check(view)
        self.assertEqual(plan["campaign"], execution.frozen.MIXED_CAMPAIGN)
        self.assertCountEqual(plan["scopes"], self.campaign["routes"])
        record = plan["activation"]
        self.assertEqual(record["schema"], execution.SCHEMA)
        self.assertEqual(record["fresh_execution_head"], view["head"])
        self.assertEqual(record["previous_head"], view["previous"])
        self.assertEqual((record["scope_count"], record["root_count"]), (59, 174))
        self.assertFalse(record["prior_proof_receipts_reused"])
        self.assertFalse(record["proof_acceptance"])
        self.assertFalse(plan["proof_acceptance"])

    def test_wrong_head_previous_parent_or_ancestry_rejects(self):
        for field, value in (("head", "HEAD"), ("previous", "2" * 39),
                             ("head", "2" * 40), ("parents", []),
                             ("parents", ["3" * 40]), ("parents", ["2" * 40, "3" * 40]),
                             ("previous_ancestor", False), ("reviewed_ancestor", False)):
            view = self.view()
            view[field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                self.check(view)

    def test_v2_canonical_child_retains_the_complete_fresh_campaign(self):
        view = self.view(execution.repair_v2)
        plan = self.check(view)
        self.assertEqual(len(plan["scopes"]), 59)
        self.assertEqual(plan["activation"]["root_count"], 174)
        self.assertEqual(plan["activation"]["source_policy"]["repair_source_epoch"],
                         execution.repair_v2.SCHEMA)
        self.assertFalse(plan["proof_acceptance"])
        self.assertFalse(plan["activation"]["prior_proof_receipts_reused"])

    def test_v2_epoch_cannot_relabel_v1_predecessor_or_mix_policy_versions(self):
        for field in ("repair_predecessor", "repair_predecessor_path_policy"):
            view = self.view(execution.repair_v2)
            legacy = self.view()["current_report"][field]
            for name in ("current_report", "previous_report"):
                view[name][field] = legacy
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check(view)
        view = self.view(execution.repair_v2)
        view["previous_report"] = self.view()["previous_report"]
        with self.assertRaisesRegex(ValueError, "source policy or authored identity changed"):
            self.check(view)

    def test_unknown_or_unhashable_epoch_never_selects_an_inspector(self):
        for epoch in ("RHRC_STEP4_QUALIFICATION_REPAIR_SOURCE_V3", None, [], {}, True):
            report = self.view()["current_report"]
            report["repair_source_epoch"] = epoch
            with self.subTest(epoch=epoch), self.assertRaises(ValueError):
                execution.repair_policy(report)

    def test_wrong_report_head_or_tree_rejects(self):
        for report in ("current_report", "previous_report"):
            for field in ("checked_commit", "checked_tree"):
                view = self.view()
                view[report][field] = "0" * 40
                with self.subTest(report=report, field=field), self.assertRaises(ValueError):
                    self.check(view)

    def test_policy_epoch_authored_identity_or_admission_changes_reject(self):
        for field, value in (("path_policy", "0" * 64), ("repair_authored", "0" * 40),
                             ("repair_source_epoch", "OTHER"), ("repair_predecessor", "0" * 40),
                             ("schema", "OTHER"), ("status", "PROOF_ACCEPTED"),
                             ("canonical_product_count", 76), ("preserved_matching_registered_shards", 15),
                             ("proof_acceptance", True), ("canonical_admission", True), ("RH", "PROVED")):
            view = self.view()
            view["previous_report"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check(view)
        view = self.view()
        view["current_report"].pop("repair_authored")
        with self.assertRaises(ValueError):
            self.check(view)

    def test_noncanonical_shard_mode_addition_deletion_and_empty_delta_reject(self):
        for kind in ("source", "shard", "mode", "addition", "deletion", "empty"):
            view = self.view()
            product = sorted(self.active - execution.source.REGISTERED_SHARDS)[0]
            if kind == "source":
                view["current"]["proof.lean"] = (*execution.REGULAR, "0" * 40)
            elif kind == "shard":
                shard = sorted(execution.source.REGISTERED_SHARDS)[0]
                view["current"][shard] = (*execution.REGULAR, "0" * 40)
            elif kind == "mode":
                view["current"][product] = ("120000", "blob", "0" * 40)
            elif kind == "addition":
                view["current"]["new.json"] = (*execution.REGULAR, "0" * 40)
            elif kind == "deletion":
                del view["current"][product]
            else:
                view["current"] = view["before"].copy()
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                self.check(view)

    def test_wrong_canonical_inventory_cannot_admit_an_authored_path(self):
        view = self.view()
        active = set(view["active"])
        active.remove(sorted(active - execution.source.REGISTERED_SHARDS)[0])
        active.add("proof.lean")
        view["active"] = active
        with self.assertRaisesRegex(ValueError, "canonical inventory"):
            self.check(view)

    def test_changed_uncommitted_incomplete_or_wrong_registry_marker_rejects(self):
        original = json.loads(self.marker)
        variants = [self.marker + b"\n"]
        for change in ({"scopes": original["scopes"][:-1]}, {"scopes": ["all"]},
                       {"scopes": [*original["scopes"], original["scopes"][0]]},
                       {"schema": execution.frozen.ACTIVATION_SCHEMA},
                       {"registry_sha256": {"r2-successor": "0" * 64, "r3": execution.frozen.REGISTRY_SHA256}},
                       {"reviewed_predecessor": "HEAD"}):
            variants.append((json.dumps({**original, **change}) + "\n").encode())
        for index, marker in enumerate(variants):
            view = self.view()
            view["marker"] = marker
            if index:
                row = (*execution.REGULAR, execution.git_blob(marker))
                view["before"][execution.MARKER] = view["current"][execution.MARKER] = row
            with self.subTest(variant=index), self.assertRaises(ValueError):
                self.check(view)

    def test_all_44_r3_scopes_cannot_replace_the_59_scope_campaign(self):
        campaign = copy.deepcopy(self.campaign)
        for name in execution.frozen.probes.SCOPE_COUNTS:
            del campaign["routes"][name]
            del campaign["digests"][name]
        self.assertEqual(len(campaign["routes"]), 44)
        with self.assertRaises(ValueError):
            self.check(campaign=campaign)
        campaign = copy.deepcopy(self.campaign)
        campaign["root_count"] = 173
        with self.assertRaises(ValueError):
            self.check(campaign=campaign)

    def inherited_plan(self, args, value):
        self.assertEqual(args.scope, None)
        args.out.write_text(json.dumps(value))

    def request(self, view):
        return SimpleNamespace(repo=self.repo, head=view["head"], previous_head=view["previous"])

    def test_changed_marker_delegates_the_frozen_planner_without_altering_its_plan(self):
        view = self.view()
        inherited = {"scopes": ["reviewed-scope"], "campaign": "reviewed", "activation": {"unchanged": True}}
        with patch.object(execution.source, "validate_descendant", return_value=view["current_report"]) as validate, \
             patch.object(execution.frozen, "matrix_plan", side_effect=lambda args: self.inherited_plan(args, inherited)) as legacy, \
             patch.object(execution.source, "tree", side_effect=AssertionError("canonical path used")):
            self.assertEqual(execution.matrix_plan(self.request(view)), inherited)
        validate.assert_called_once_with(self.repo, require_clean=True)
        self.assertEqual(legacy.call_count, 1)

    def test_invalid_full_source_policy_never_calls_the_planner(self):
        with patch.object(execution.source, "validate_descendant", side_effect=ValueError("invalid source")), \
             patch.object(execution.frozen, "matrix_plan") as legacy:
            with self.assertRaisesRegex(ValueError, "invalid source"):
                execution.matrix_plan(self.request(self.view()))
        legacy.assert_not_called()

    def test_valid_authored_or_empty_successor_stays_source_only(self):
        inherited = {"scopes": [], "campaign": "source-only", "activation": None}
        for kind in ("empty", "authored"):
            view = self.view()
            view["current"] = view["before"].copy()
            if kind == "authored":
                view["current"]["proof.lean"] = (*execution.REGULAR, "0" * 40)
            with self.subTest(kind=kind), \
                 patch.object(execution.source, "validate_descendant", return_value=view["current_report"]), \
                 patch.object(execution.frozen, "matrix_plan", side_effect=lambda args: self.inherited_plan(args, inherited)), \
                 patch.object(execution.source, "tree", side_effect=[view["before"], view["current"]]), \
                 patch.object(execution.source, "baseline", return_value=({}, self.active, {})), \
                 patch.object(execution.repair, "inspect", side_effect=AssertionError("canonical path used")):
                self.assertEqual(execution.matrix_plan(self.request(view)), inherited)

    def test_canonical_dispatch_rechecks_previous_committed_policy_and_all_registries(self):
        view = self.view()
        inherited = {"scopes": [], "campaign": "source-only", "activation": None}
        with patch.object(execution.source, "validate_descendant", return_value=view["current_report"]), \
             patch.object(execution.frozen, "matrix_plan", side_effect=lambda args: self.inherited_plan(args, inherited)), \
             patch.object(execution.source, "tree", side_effect=[view["before"], view["current"]]), \
             patch.object(execution.source, "baseline", return_value=({}, self.active, {})), \
             patch.object(execution, "git", side_effect=[view["previous_tree"].encode(), view["previous"].encode()]), \
             patch.object(execution, "ancestor", return_value=True), \
             patch.object(execution.repair, "inspect", return_value=view["previous_report"]) as inspect, \
             patch.object(execution, "full_campaign", return_value=self.campaign) as census:
            result = execution.matrix_plan(self.request(view))
        self.assertEqual(result, self.check(view))
        inspect.assert_called_once_with(self.repo, view["previous"])
        census.assert_called_once_with(self.repo)

    def test_v2_dispatch_rechecks_the_v2_predecessor_without_falling_back_to_v1(self):
        view = self.view(execution.repair_v2)
        inherited = {"scopes": [], "campaign": "source-only", "activation": None}
        with patch.object(execution.source, "validate_descendant", return_value=view["current_report"]), \
             patch.object(execution.frozen, "matrix_plan", side_effect=lambda args: self.inherited_plan(args, inherited)), \
             patch.object(execution.source, "tree", side_effect=[view["before"], view["current"]]), \
             patch.object(execution.source, "baseline", return_value=({}, self.active, {})), \
             patch.object(execution, "git", side_effect=[view["previous_tree"].encode(), view["previous"].encode()]), \
             patch.object(execution, "ancestor", return_value=True), \
             patch.object(execution.repair_v2, "inspect", return_value=view["previous_report"]) as inspect, \
             patch.object(execution.repair, "inspect", side_effect=AssertionError("V1 fallback used")), \
             patch.object(execution, "full_campaign", return_value=self.campaign):
            result = execution.matrix_plan(self.request(view))
        self.assertEqual(result, self.check(view))
        inspect.assert_called_once_with(self.repo, view["previous"])


if __name__ == "__main__":
    unittest.main()
