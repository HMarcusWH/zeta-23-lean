"""Reject schema-only admission, lost historical policy and acceptance claims."""
from copy import deepcopy
from pathlib import Path
import unittest
from unittest.mock import patch

import check_legacy_source as check


class LegacySourceControls(unittest.TestCase):
    def record(self, schema=check.INTEGRATED_SCHEMA):
        row = {"schema": schema, "status": "PASS_SOURCE_SCOPE_ONLY", "checked_commit": "a" * 40,
               "checked_tree": "b" * 40, "path_policy": "c" * 64, "manifest_sha256": "d" * 64,
               "current_compiler_accepted": False, "full_round4_accepted": False,
               "RH": "OPEN", "Step4": "OPEN"}
        if schema == check.LEGACY_SCHEMA:
            row.update(base=check.post299.PARENT, base_tree=check.post299.PARENT_TREE,
                       historical_v1_source_policy=check.original.AUDITED_PATH_POLICY,
                       successor_human_review="PENDING")
        else:
            row.update(proof_acceptance=False, independent_approval=False, canonical_admission=False,
                       generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED", C1="OPEN")
        return row

    def test_explicit_historical_and_integrated_profiles_keep_nonacceptance(self):
        for schema in (check.LEGACY_SCHEMA, check.INTEGRATED_SCHEMA):
            row = self.record(schema)
            result = check.project_inspection(row)
            self.assertEqual(result["source_schema"], schema)
            self.assertEqual(result["schema"], check.SCHEMA)
            self.assertIs(result["full_round4_accepted"], False)
            self.assertIs(result["proof_acceptance"], False)
            self.assertEqual(result["successor_human_review"], "PENDING")
            self.assertEqual(result["C1"], "OPEN")

    def test_unknown_schema_or_missing_explicit_hold_rejected(self):
        for key in ("schema", "status", "proof_acceptance", "canonical_admission", "independent_approval",
                    "current_compiler_accepted", "full_round4_accepted", "C1", "generated_freshness"):
            bad = self.record()
            del bad[key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                check.project_inspection(bad)
        bad = self.record()
        bad["schema"] = "FUTURE_GREEN_WRAPPER"
        with self.assertRaisesRegex(ValueError, "schema"):
            check.project_inspection(bad)

    def test_acceptance_or_review_promotion_is_rejected(self):
        for schema in (check.LEGACY_SCHEMA, check.INTEGRATED_SCHEMA):
            for key, value in (("proof_acceptance", True), ("canonical_admission", True),
                               ("independent_approval", True), ("step4_proof_acceptance", True),
                               ("full_round4_accepted", True), ("current_compiler_accepted", True),
                               ("successor_human_review", "APPROVED"), ("RH", "PROVED"),
                               ("C1", "PROVED"), ("Step4", "PROVED")):
                bad = self.record(schema)
                bad[key] = value
                with self.subTest(schema=schema, key=key), self.assertRaises(ValueError):
                    check.project_inspection(bad)

    def test_historical_reanchor_or_policy_replacement_rejected(self):
        for key in ("base", "base_tree", "historical_v1_source_policy"):
            bad = self.record(check.LEGACY_SCHEMA)
            bad[key] = "0" * len(bad[key])
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "historical V3"):
                check.project_inspection(bad)

    def test_serialized_source_must_equal_fresh_authentication(self):
        current = self.record()
        with patch.object(check.cli, "validate_descendant", return_value=current) as authenticate:
            altered = deepcopy(current)
            altered["path_policy"] = "e" * 64
            with self.assertRaisesRegex(ValueError, "fresh current-source"):
                check.verify_inspection(Path("."), altered)
            authenticate.assert_called_once_with(Path(".").resolve(), require_clean=True)

    def test_history_failure_and_manifest_drift_are_not_downgraded(self):
        row = self.record()
        with patch.object(check.cli, "validate_descendant", return_value=row):
            with patch.object(check, "historical_contract", side_effect=ValueError("missing historical ancestry")):
                with self.assertRaisesRegex(ValueError, "historical ancestry"):
                    check.verify_inspection(Path("."), row)
            with patch.object(check, "historical_contract", return_value={"manifest_sha256": "f" * 64}):
                with self.assertRaisesRegex(ValueError, "manifest binding"):
                    check.verify_inspection(Path("."), row)


if __name__ == "__main__":
    unittest.main()
