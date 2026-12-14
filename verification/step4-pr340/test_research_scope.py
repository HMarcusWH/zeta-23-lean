"""DRAFT controls for the new independent research census and original holds."""

import copy
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import qualify_research as qualify


class ResearchScopeControls(unittest.TestCase):
    def setUp(self):
        self.data = qualify.load_catalog()

    def test_exact_three_module_49_theorem_census_and_literal_fixture_bytes(self):
        self.assertEqual(len(self.data["rows"]), 49)
        self.assertEqual([m["theorem_count"] for m in self.data["modules"]], [13, 19, 17])
        for module in self.data["modules"]:
            raw = (qualify.HERE / Path(module["fixture"]["path"]).name).read_bytes()
            self.assertEqual(sha256(raw).hexdigest(), module["fixture"]["sha256"])
            self.assertEqual(qualify.blob(raw), module["fixture"]["blob"])
            self.assertEqual(raw.count(b"\ndef E_"), module["theorem_count"])
        self.assertTrue(all(row["unit_id"] is None for row in self.data["rows"]))

    def test_omitted_duplicated_or_cross_scope_root_rejects(self):
        for kind in ("missing", "duplicate", "other-scope"):
            data = copy.deepcopy(self.data)
            if kind == "missing":
                data["rows"].pop()
            elif kind == "duplicate":
                data["rows"][-1] = data["rows"][0]
            else:
                data["rows"][0]["scope"] = "another-scope"
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                qualify.validate_catalog(data)

    def test_full_residual_omitted_hilbert_instances_reject_at_frozen_fixture_boundary(self):
        module = next(m for m in self.data["modules"] if m["scope"] == "pr340-scalar-dual")
        expected = module["fixture"]
        raw = (qualify.HERE / Path(expected["path"]).name).read_bytes()
        qualify.authenticate_fixture(raw, expected)
        prefix = "def E_full_residual : Prop :=\n  ∀ {E : Type*} [NormedAddCommGroup E] "
        retained = "[InnerProductSpace ℂ E] [CompleteSpace E] "
        self.assertEqual(raw.count((prefix + retained).encode()), 1)
        bad = raw.replace((prefix + retained).encode(), prefix.encode(), 1)
        with self.assertRaisesRegex(ValueError, "Frozen research expected-type fixture changed"):
            qualify.authenticate_fixture(bad, expected)

    def test_source_epoch_original_units_and_acceptance_promotion_reject(self):
        replacements = {"schema": "unknown", "research_head": "0" * 40,
                        "research_tree": "0" * 40, "lean": "another-version",
                        "mathlib": "0" * 40, "original_pr333_contract_units": 235,
                        "original_pr333_contracts_modified": True,
                        "proof_acceptance": True, "supplier_promotions": 1}
        for key, value in replacements.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                qualify.validate_catalog({**self.data, key: value})

    def test_expected_type_binding_and_original_unit_membership_cannot_change(self):
        for key, value in (("file", "other.lean"), ("expected_file", "Other"),
                           ("expected", "True"), ("unit_id", "original-unit")):
            data = copy.deepcopy(self.data)
            data["rows"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                qualify.validate_catalog(data)

    def test_catalog_bytes_are_pinned_not_just_a_recognized_schema(self):
        with tempfile.TemporaryDirectory() as work:
            file = Path(work) / "roots.json"
            data = copy.deepcopy(self.data)
            data["rows"][0]["root"] += "_changed"
            file.write_text(json.dumps(data))
            with patch.object(qualify, "CATALOG", file):
                with self.assertRaisesRegex(ValueError, "catalog changed"):
                    qualify.load_catalog()

    def test_duplicate_json_keys_reject(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            qualify.read('{"proof_acceptance":true,"proof_acceptance":false}')

    def test_ten_alternate_partitions_cover_every_original_research_root_once(self):
        self.assertEqual(len(qualify.PARTITIONS), 10)
        selected = [qualify.rows_for(self.data, scope) for scope in qualify.PARTITIONS]
        self.assertTrue(all(0 < len(rows) <= 6 for rows in selected))
        self.assertEqual(sorted([row for rows in selected for row in rows], key=lambda row: row["root"]),
                         self.data["rows"])
        for scope in qualify.SCOPES:
            self.assertEqual(len(qualify.rows_for(self.data, scope)), qualify.COUNTS[scope])
        for scope in ("pr340-local-scale-part-3", "mandatory", "pr340-scalar-dual-part--1"):
            with self.assertRaisesRegex(ValueError, "Unknown"):
                qualify.rows_for(self.data, scope)

    def test_stock_gate_requires_real_repeats_and_retains_separate_alternate_obligation(self):
        report = {"schema": qualify.SCHEMA + "_REPEAT", "scope": qualify.SCOPES[0],
                  "repeat": "PASS_INDEPENDENT_DEPENDENCY_REBUILD", "runtime_authentication": "PASS_BOTH",
                  "qualification": "PARTIAL_EVIDENCE_COMPARISON_ONLY", "proof_acceptance": False,
                  "supplier_promotions": 0}
        accepted = qualify.stock_gate(report)
        self.assertEqual(accepted["qualification"], "PASS_STOCK_TYPE_AXIOM_CLOSURE_RUNTIME_ONLY")
        self.assertEqual(accepted["alternate_campaign"], "REQUIRES_ALL_SEPARATE_PARTITIONS")
        for key, value in (("repeat", "PASS_FRESH_PROJECT_REPEAT_ONLY"),
                           ("runtime_authentication", "REQUIRES_SEPARATE_RELEASE_AUTHENTICATION"),
                           ("scope", qualify.PARTITIONS[0]), ("proof_acceptance", True),
                           ("supplier_promotions", 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                qualify.stock_gate({**report, key: value})

    def test_exact_public_imports_cannot_gain_project_dependencies_or_change_visibility(self):
        for scope, imports in qualify.SOURCE_IMPORTS.items():
            raw = "\n".join(("public " if public else "") + "import " + module for public, module in imports).encode()
            self.assertEqual(len(qualify.authenticate_imports(raw, scope)), len(imports))
            for bad in (raw + b"\nimport Zeta23.Unreviewed", raw.replace(b"public import", b"import", 1),
                        raw + b"\npublic import Mathlib"):
                with self.subTest(scope=scope), self.assertRaises(ValueError):
                    qualify.authenticate_imports(bad, scope)

    def test_closure_requires_its_own_declared_module_despite_global_theorem_namespaces(self):
        rows = qualify.rows_for(self.data, "pr340-reciprocal-blocks")
        own = "Zeta23.Step4Compression.Native.ReciprocalBlocks"
        with tempfile.TemporaryDirectory() as work:
            graph = Path(work) / "closure.jsonl"
            graph.write_text(json.dumps({"module": own}) + "\n" + json.dumps({"module": "Mathlib.Analysis.Complex.Norm"}) + "\n")
            self.assertEqual(qualify.own_module_origins(graph, rows), [own])
            for other in ("Zeta23.Step4Compression.Native.LocalScale", "Zeta23.Unreviewed", "Zeta23Arithmetic.Supplier"):
                graph.write_text(json.dumps({"module": other}) + "\n")
                with self.subTest(other=other), self.assertRaises(ValueError):
                    qualify.own_module_origins(graph, rows)


if __name__ == "__main__":
    unittest.main()
