"""Mutation controls for the composed source denominator and status boundary."""
import copy
import json
from pathlib import Path
import unittest

import check_integration as check


class IntegrationControls(unittest.TestCase):
    def setUp(self):
        here = Path(__file__).resolve().parent
        self.inputs = json.loads((here / "INPUTS.json").read_text())
        self.routes = json.loads((here / "UNIT_ROUTES.json").read_text())
        verify = here.parent
        self.frozen = [(verify / (name + ".json")).read_bytes()
                       for name in ("CONTRACTS", "CANDIDATES", "S504D_REAL_CONTRACT")]

    def test_exact_census(self):
        check.validate_manifest(self.inputs, self.routes)

    def test_donor_omission_or_duplicate(self):
        for donors in (self.inputs["donors"][:-1], [self.inputs["donors"][0]] * 9):
            bad = {**self.inputs, "donors": donors}
            with self.assertRaisesRegex(ValueError, "nine distinct"):
                check.validate_manifest(bad, self.routes)

    def test_path_omission_or_duplicate(self):
        for paths in (self.inputs["paths"][:-1], [self.inputs["paths"][0]] * 294):
            with self.assertRaisesRegex(ValueError, "294 distinct"):
                check.validate_manifest({**self.inputs, "paths": paths}, self.routes)

    def test_third_unreviewed_reconciliation(self):
        bad = copy.deepcopy(self.inputs)
        row = next(r for r in bad["paths"] if r["accepted_blob"] == r["donor_blob"])
        row["accepted_blob"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "reconciliation"):
            check.validate_manifest(bad, self.routes)

    def test_native_root_denominator_and_epoch(self):
        for mutation in ("duplicate", "epoch", "unit"):
            bad = copy.deepcopy(self.routes)
            roots = bad["mandatory_native"]["effective_mappings"]
            if mutation == "duplicate":
                roots[-1] = roots[0]
            elif mutation == "epoch":
                roots[0]["epoch"] = "compact"
            else:
                roots[0]["unit_id"] = "S5.NOT_REGISTERED"
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                check.validate_manifest(self.inputs, bad)

    def test_proof_promotion_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "cannot accept proofs"):
            check.validate_manifest({**self.inputs, "proof_acceptance": True}, self.routes)
        bad = copy.deepcopy(self.routes)
        bad["units"][0]["composed_source_qualification"] = "PASS"
        with self.assertRaisesRegex(ValueError, "must not assert execution"):
            check.validate_manifest(self.inputs, bad)

    def test_original_unit_omission(self):
        bad = {**self.routes, "units": self.routes["units"][:-1]}
        with self.assertRaisesRegex(ValueError, "186 distinct"):
            check.validate_manifest(self.inputs, bad)

    def test_claim_flags_are_preserved(self):
        with self.assertRaisesRegex(ValueError, "claim flags"):
            check.validate_manifest({**self.inputs, "claim_flags": ["RH_PROVED"]}, self.routes)

    def test_exact_frozen_route_recomputation(self):
        check.validate_routes(self.inputs, self.routes, *self.frozen)

    def test_frozen_fixture_omission(self):
        for field in ("frozen_expected_blobs", "frozen_registry_blobs"):
            bad = copy.deepcopy(self.inputs)
            bad[field].pop(next(iter(bad[field])))
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "inventory differs"):
                check.validate_manifest(bad, self.routes)

    def test_wrong_non_native_root_and_frozen_fields(self):
        for field in ("root", "frozen_role", "frozen_statement", "mandatory_support"):
            bad = copy.deepcopy(self.routes)
            if field == "root":
                bad["units"][0]["effective_candidate_mappings"][0]["root"] += "Wrong"
            elif field == "mandatory_support":
                bad["units"][0][field] = False
            else:
                bad["units"][0][field] = "changed"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "unit routes"):
                check.validate_routes(self.inputs, bad, *self.frozen)

    def test_census_and_registry_provenance(self):
        for field in ("frozen_census", "source_candidates_blob", "source_contracts_blob"):
            bad = copy.deepcopy(self.routes)
            if field == "frozen_census":
                bad[field]["units"] = 187
            else:
                bad[field] = "0" * 40
            with self.subTest(field=field), self.assertRaises(ValueError):
                check.validate_routes(self.inputs, bad, *self.frozen)

    def test_real_contract_and_research_hold_cannot_drift(self):
        for mutation in ("override", "hold", "native"):
            bad = copy.deepcopy(self.routes)
            if mutation == "override":
                bad["existing_s504d_override"]["expected"] = "True"
            elif mutation == "hold":
                next(u for u in bad["units"] if u["research_hold"])["research_hold"] = False
            else:
                bad["mandatory_native"]["effective_mappings"][0]["proof_authority"] = True
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                check.validate_routes(self.inputs, bad, *self.frozen)


if __name__ == "__main__":
    unittest.main()
