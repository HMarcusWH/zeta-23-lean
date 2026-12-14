"""The mandatory split is an exact census, never an optional subset gate."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import aggregate_mandatory as aggregate
import qualify


class MandatoryPartitionControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows, _ = qualify.rows_for(qualify.REPO, "mandatory")

    def binding(self):
        return {"scope": "mandatory", "head": "a" * 40, "tree": "b" * 40,
                "root_denominator": 48, "unit_denominator": 46, "rows": deepcopy(self.rows),
                "proof_acceptance": False}

    def reports(self):
        reports = {}
        for index, name in enumerate(qualify.MANDATORY_PARTITIONS):
            rows = qualify.mandatory_partition(self.rows, name)
            reports[name] = {"schema": qualify.SCHEMA + "_REPEAT", "scope": name,
                "head": "a" * 40, "tree": "b" * 40, "roots": deepcopy(rows),
                "root_denominator": len(rows), "unit_denominator": len({row["unit_id"] for row in rows}),
                "repeat": "PASS_INDEPENDENT_DEPENDENCY_REBUILD", "alternate": "PASS_BOTH",
                "runtime_authentication": "PASS_BOTH", "qualification": "PASS_SCOPED_SUPPORT_GATES_NO_PROJECT_ADMISSION",
                "proof_acceptance": False, "supplier_promotions": 0,
                "input_receipts": [f"{index * 2 + 1:064x}", f"{index * 2 + 2:064x}"]}
        return reports

    def test_exact_frozen_census_split_and_join(self):
        parts = [qualify.mandatory_partition(self.rows, name) for name in qualify.MANDATORY_PARTITIONS]
        self.assertEqual([len(part) for part in parts], [6] * 8)
        self.assertEqual(Counter(row["root"] for part in parts for row in part),
                         Counter(row["root"] for row in self.rows))
        result = aggregate.combine(self.binding(), self.reports())
        self.assertEqual((result["root_denominator"], result["unit_denominator"]), (48, 46))
        self.assertEqual(result["roots"], self.rows)
        self.assertFalse(result["proof_acceptance"])

    def test_denominator_change_and_unknown_partition_rejected(self):
        for rows, name in ((self.rows[:-1], qualify.MANDATORY_PARTITIONS[0]),
                           (self.rows, "mandatory-part-8"), (self.rows + [self.rows[0]], "mandatory-part-0")):
            with self.assertRaises(ValueError):
                qualify.mandatory_partition(rows, name)

    def test_missing_extra_or_substituted_partition_rejected(self):
        for mutation in ("missing", "extra", "duplicate"):
            reports = self.reports()
            if mutation == "missing":
                reports.pop(qualify.MANDATORY_PARTITIONS[-1])
            elif mutation == "extra":
                reports["mandatory-part-8"] = reports[qualify.MANDATORY_PARTITIONS[0]]
            else:
                reports[qualify.MANDATORY_PARTITIONS[-1]] = reports[qualify.MANDATORY_PARTITIONS[0]]
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                aggregate.combine(self.binding(), reports)

    def test_each_exact_root_type_mapping_and_unit_count_is_required(self):
        for mutation in ("missing", "duplicate", "substitute", "expected", "count", "unit"):
            reports = self.reports()
            one = reports[qualify.MANDATORY_PARTITIONS[0]]
            if mutation == "missing":
                one["roots"].pop()
            elif mutation == "duplicate":
                one["roots"][-1] = one["roots"][0]
            elif mutation == "substitute":
                one["roots"][-1] = reports[qualify.MANDATORY_PARTITIONS[1]]["roots"][0]
            elif mutation == "expected":
                one["roots"][0]["expected"] = "True"
            elif mutation == "count":
                one["root_denominator"] -= 1
            else:
                one["unit_denominator"] -= 1
            with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "census"):
                aggregate.combine(self.binding(), reports)

    def test_source_schema_scope_and_all_full_gates_required(self):
        replacements = {"schema": "PR333_NATIVE_FULL_SCOPE_V1_REPEAT", "scope": "mandatory",
            "head": "c" * 40, "tree": "c" * 40, "repeat": "PASS_FRESH_PROJECT_REPEAT_ONLY",
            "alternate": "INCOMPLETE", "runtime_authentication": "REQUIRES_SEPARATE_RELEASE_AUTHENTICATION",
            "qualification": "PARTIAL_EVIDENCE_COMPARISON_ONLY", "proof_acceptance": True,
            "supplier_promotions": 1}
        for key, value in replacements.items():
            reports = self.reports()
            reports[qualify.MANDATORY_PARTITIONS[0]][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                aggregate.combine(self.binding(), reports)

    def test_missing_or_copied_receipt_not_an_independent_pair(self):
        for values in ([], ["c" * 64], ["c" * 64, "c" * 64], ["label-a", "label-b"]):
            reports = self.reports()
            reports[qualify.MANDATORY_PARTITIONS[0]]["input_receipts"] = values
            with self.assertRaisesRegex(ValueError, "distinct retained"):
                aggregate.combine(self.binding(), reports)

    def test_only_current_attempt_complete_artifact_inventory_is_joined(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "parts"
            root.mkdir()
            for name, row in self.reports().items():
                folder = root / f"integrated-native-partition-{name}-42-1"
                folder.mkdir()
                (folder / "native-full-gate.json").write_text(json.dumps(row))
            with patch.object(qualify, "bind_repo", return_value=self.binding()):
                result = aggregate.aggregate(qualify.REPO, root, Path(work) / "full.json", "42", "1")
                self.assertEqual(result["partition_count"], 8)
                self.assertEqual(len(result["partition_receipt_sha256"]), 8)
                with self.assertRaisesRegex(ValueError, "artifact inventory"):
                    aggregate.aggregate(qualify.REPO, root, Path(work) / "wrong.json", "42", "2")
                (root / "unexpected").mkdir()
                with self.assertRaisesRegex(ValueError, "artifact inventory"):
                    aggregate.aggregate(qualify.REPO, root, Path(work) / "extra.json", "42", "1")

    def test_duplicate_json_keys_are_rejected(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "report.json"
            path.write_text('{"scope":"mandatory-part-0","scope":"mandatory-part-1"}')
            with self.assertRaisesRegex(ValueError, "duplicate field"):
                aggregate.read(path)

    def test_workflow_schedules_the_same_complete_partition_set(self):
        text = (qualify.REPO / ".github/workflows/step4-pr333-integrated-pair.yml").read_text()
        declared = re.findall(r"inputs\.scope == 'mandatory' && '(\[\"mandatory-part-[^']+\])'", text)
        self.assertEqual(len(declared), 2)
        self.assertTrue(all(tuple(json.loads(row)) == qualify.MANDATORY_PARTITIONS for row in declared))
        self.assertIn("needs: native-comparison", text)
        self.assertIn("native/aggregate_mandatory.py", text)


if __name__ == "__main__":
    unittest.main()
