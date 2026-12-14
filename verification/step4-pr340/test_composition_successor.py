"""Check explicit V1/V2 receipt consumption without changing original research."""

import copy
from hashlib import sha256
import json
from pathlib import Path
import unittest

import qualify_research as research
import route_research as route
from test_route_research import source_report, HEAD, TREE, REPAIRED, AUTHORED


V1 = "RHRC_STEP4_RESEARCH_COMPOSITION_V1"
V2 = "RHRC_STEP4_RESEARCH_COMPOSITION_V2"


def evidence(epoch):
    report = source_report()
    report["composition_source_epoch"] = epoch
    policy = {"schema": epoch, "research": research.RESEARCH, "repaired": REPAIRED,
              "authored": AUTHORED, "proof_acceptance": False, "step4_proof_acceptance": False,
              "independent_approval": False, "canonical_admission": False}
    if epoch == V2:
        policy.update(previous=research.PREVIOUS_COMPOSITION,
                      previous_policy_sha256=research.PREVIOUS_COMPOSITION_POLICY)
        report.update(composition_predecessor=research.PREVIOUS_COMPOSITION,
                      composition_predecessor_path_policy=research.PREVIOUS_COMPOSITION_POLICY,
                      composition_seal_commit="e" * 40)
    raw = json.dumps(policy, sort_keys=True).encode()
    report["path_policy"] = sha256(raw).hexdigest()
    return report, policy, raw


class CompositionConsumerControls(unittest.TestCase):
    def test_exact_v1_and_v2_select_different_policy_files(self):
        for epoch in (V1, V2):
            report, policy, raw = evidence(epoch)
            self.assertEqual(research.composition_policy_path(report), research.COMPOSITION_POLICIES[epoch])
            self.assertEqual(research.composition_record(report, raw, HEAD, TREE), policy)
            route.validate_source_report(report, HEAD, REPAIRED, epoch=epoch)
        self.assertNotEqual(research.COMPOSITION_POLICIES[V1], research.COMPOSITION_POLICIES[V2])

    def test_v2_cannot_be_consumed_by_the_historical_v1_route(self):
        report, _, _ = evidence(V2)
        with self.assertRaisesRegex(ValueError, "complete current composition"):
            route.validate_source_report(report, HEAD, REPAIRED)
        for epoch in (None, "RHRC_STEP4_RESEARCH_COMPOSITION_V3", "V2", [], {}):
            with self.assertRaises(ValueError):
                research.composition_policy_path({**report, "composition_source_epoch": epoch})
            with self.assertRaises(ValueError):
                route.validate_source_report({**report, "composition_source_epoch": epoch},
                                             HEAD, REPAIRED, epoch=epoch)

    def test_relabeling_old_policy_or_splicing_a_different_head_tree_or_digest_rejects(self):
        report, _, raw = evidence(V2)
        _, _, historical = evidence(V1)
        for contents in (historical, raw + b" "):
            with self.assertRaises(ValueError):
                research.composition_record(report, contents, HEAD, TREE)
        for field, value in (("checked_commit", "f" * 40), ("checked_tree", "f" * 40),
                             ("path_policy", "0" * 64), ("composition_authored", "f" * 40),
                             ("composition_research", "f" * 40), ("composition_repaired", "f" * 40)):
            with self.subTest(field=field), self.assertRaises(ValueError):
                research.composition_record({**report, field: value}, raw, HEAD, TREE)

    def test_v2_requires_exact_preserved_prior_policy_and_a_separate_source_seal(self):
        report, _, raw = evidence(V2)
        for field, value in (("composition_predecessor", research.RESEARCH),
                             ("composition_predecessor_path_policy", "0" * 64),
                             ("composition_seal_commit", None),
                             ("composition_seal_commit", "0" * 40)):
            with self.subTest(field=field), self.assertRaises(ValueError):
                research.composition_record({**report, field: value}, raw, HEAD, TREE)
            with self.subTest(field=field), self.assertRaises(ValueError):
                route.validate_source_report({**report, field: value}, HEAD, REPAIRED, epoch=V2)

    def test_mutated_policy_cannot_pass_even_after_its_digest_is_recalculated(self):
        report, policy, _ = evidence(V2)
        changes = {"previous": research.RESEARCH, "previous_policy_sha256": "0" * 64,
                   "schema": V1, "research": "f" * 40, "repaired": "0" * 40,
                   "authored": "0" * 40, "proof_acceptance": True,
                   "step4_proof_acceptance": True, "canonical_admission": True,
                   "independent_approval": True}
        for field, value in changes.items():
            mutated = json.dumps({**policy, field: value}, sort_keys=True).encode()
            changed_report = {**report, "path_policy": sha256(mutated).hexdigest()}
            with self.subTest(field=field), self.assertRaises(ValueError):
                research.composition_record(changed_report, mutated, HEAD, TREE)

    def test_v2_route_preserves_full_research_census_and_all_scientific_holds(self):
        report, _, _ = evidence(V2)
        changes = {"canonical_product_count": 76, "preserved_matching_registered_shards": 15,
                   "proof_acceptance": True, "step4_proof_acceptance": True,
                   "current_compiler_accepted": True, "canonical_admission": True,
                   "independent_approval": True, "RH": "PROVED", "C1": "PROVED", "Step4": "PROVED"}
        for field, value in changes.items():
            with self.subTest(field=field), self.assertRaises(ValueError):
                route.validate_source_report({**report, field: value}, HEAD, REPAIRED, epoch=V2)
        data = research.load_catalog()
        self.assertEqual(len(data["rows"]), 49)
        self.assertEqual([module["theorem_count"] for module in data["modules"]], [13, 19, 17])

    def test_every_combined_head_uses_full_composition_authorized_supplemental_route(self):
        repo = research.HERE.parents[1]
        raw = (repo / route.source_path("r2-composition")).read_bytes()
        rendered = route.render("r2-composition", raw).decode()
        self.assertEqual(rendered.count(route.SUPPLEMENTAL_REPLACEMENT), 1)
        self.assertNotIn(route.ORIGINAL_SUPPLEMENTAL, rendered)
        self.assertNotIn('"$root/supplemental_execution.py" matrix', rendered)
        self.assertIn('verification/step4-pr340/route_research.py supplemental', rendered)
        # A generated-only child follows this same unconditional full-source
        # wrapper; the PR333 previous-head repair inspector is never selected.
        start = rendered.index(route.SUPPLEMENTAL_REPLACEMENT)
        self.assertNotIn("previous-head", rendered[start:start + len(route.SUPPLEMENTAL_REPLACEMENT)])

    def test_production_source_gate_runs_both_versioned_successor_suites(self):
        workflow = (research.HERE.parents[1] / ".github/workflows/step4-pr340-research.yml").read_text()
        self.assertIn("test_step4_research_composition_scope", workflow)
        self.assertIn("test_step4_research_composition_v2_scope", workflow)
        self.assertIn("verification/step4-pr340/test_composition_successor.py", workflow)
        self.assertIn("for mode in normal optimized", workflow)


if __name__ == "__main__":
    unittest.main()
