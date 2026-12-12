#!/usr/bin/env python3
"""Verify exact registry and root-specific policy behavior without Lean."""

import copy
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import supplemental


class RoutingTest(unittest.TestCase):
    def setUp(self):
        self.registry = json.loads(supplemental.REGISTRY.read_bytes())

    def test_population_and_existing_fixture_aliases(self):
        supplemental.validated_registry(self.registry, supplemental.REPO)
        fixtures = self.registry["fixtures"]
        for alias in ("R3Expected.F001", "R3Expected.F002", "R3Expected.F003"):
            donor_paths = [f for f in fixtures if f["donor_module"] == alias]
            self.assertEqual(len(donor_paths), 2)
            self.assertNotEqual(donor_paths[0]["module"], donor_paths[1]["module"])
            for f in donor_paths:
                self.assertEqual(supplemental.probes.blob((supplemental.REPO / f["path"]).read_bytes()),
                                 f["blob"])

    def test_mutated_route_is_rejected(self):
        altered = copy.deepcopy(self.registry)
        row = next(r for r in altered["roots"] if r["id"] == "R3-03-FU.08")
        row["dependency_policy"]["required_actual_inputs"].remove("Data.m48_marked_intermediate_family_matrix")
        with self.assertRaisesRegex(ValueError, "registry differs"):
            supplemental.validated_registry(altered, supplemental.REPO, check_files=False)

    def test_r2_repairs_change_only_the_reviewed_source_identities(self):
        repo = supplemental.REPO
        frozen = json.loads((supplemental.R2 / "SUPPLEMENTAL_ROOTS.json").read_bytes())
        live = supplemental.r2_successor_registry(repo)
        affected = set()
        for old, new in zip(frozen["roots"], live["roots"], strict=True):
            if old != new:
                self.assertNotEqual(old["source_blob"], new["source_blob"])
                self.assertNotEqual(old["source_sha256"], new["source_sha256"])
                affected.add(new["id"])
                for key in ("source_commit", "source_blob", "source_sha256"):
                    old[key] = new[key]
        self.assertEqual(affected, {f"R2-04.{i:02}" for i in range(1, 4)} |
                         {f"R2-05.{i}" for i in range(13, 19)} | {"R2-07.01", "R2-07.02"})
        frozen["schema"] = supplemental.R2_SUCCESSOR_SCHEMA
        self.assertEqual(live, frozen)
        for scope in ("universal-clearance", "window-countermodel", "s2-endpoint-generic"):
            with self.subTest(scope=scope):
                altered = copy.deepcopy(live)
                row = next(r for r in altered["roots"] if r["scope"] == scope)
                row["source_blob"] = "0" * 40
                with self.assertRaisesRegex(ValueError, "reviewed source binding"):
                    supplemental.validated_registry(altered, repo, check_files=False)

    def test_selected_origins_are_bound_to_the_actual_compiler_sources(self):
        _, record, roots = supplemental.registry(supplemental.REPO, "r3-actual-selected-endpoint-completion")
        self.assertEqual(len(roots), 2)
        for root in roots:
            policy = root["dependency_policy"]
            origins = policy["required_origins"]
            self.assertEqual(len(origins), 32)
            self.assertEqual(set(origins), set(policy["required_actual_inputs"]))
            self.assertEqual(origins["HasType.prod"], "Zeta23Arithmetic.New.Core.ModuleIndex")
        sources = record["selected_origin_source_bindings"]
        self.assertEqual(len(sources), 25)
        stock = {"project_source_sha256": {"project-sources/" + path: source["sha256"]
                                           for path, source in sources.items()}}
        supplemental.check_selected_stage_bindings(record, stock)
        stock["project_source_sha256"]["project-sources/Zeta23Arithmetic/New/Core/ModuleIndex.lean"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "different required origin source.+ModuleIndex.lean"):
            supplemental.check_selected_stage_bindings(record, stock)

    def test_selected_m48_transition_rejects_unreviewed_sources(self):
        repo = supplemental.REPO
        lock = json.loads(supplemental.SELECTED_ORIGIN_LOCK.read_bytes())
        definition = lock["definitions"]["Data.m48_level_projected_index"]
        path = definition["path"]
        frozen = {k: definition[k] for k in ("sha256", "blob")}
        current = (repo / path).read_bytes()
        effective = {"sha256": supplemental.probes.digest(current), "blob": supplemental.probes.blob(current)}
        self.assertNotEqual(frozen, effective)
        self.assertEqual(supplemental.selected_m48_binding(repo, frozen, check_files=True), effective)
        with self.assertRaisesRegex(ValueError, "M48 origin preimage"):
            supplemental.selected_m48_binding(repo, effective, check_files=False)
        altered = {**effective, "sha256": supplemental.probes.digest(current + b"\n")}
        with patch.dict(supplemental.M48_TRANSITION, after=altered):
            with self.assertRaisesRegex(ValueError, "M48 proof transition"):
                supplemental.selected_m48_binding(repo, frozen, check_files=True)
        for schema in (supplemental.SELECTED_ENDPOINT_SCHEMA, supplemental.SELECTED_TERMINAL_SCHEMA):
            with self.subTest(schema=schema):
                _, record = supplemental.central_registry(schema, repo)
                sources = record["selected_origin_source_bindings"]
                self.assertEqual(sources[path], effective)
                stock = {"project_source_sha256": {"project-sources/" + p: s["sha256"]
                                                   for p, s in sources.items()}}
                stock["project_source_sha256"]["project-sources/" + path] = frozen["sha256"]
                with self.assertRaisesRegex(ValueError, "different required origin source.+M48HybridNormalization"):
                    supplemental.check_selected_stage_bindings(record, stock)

    def test_alternative_gwin_retains_original_freeze_without_changing_canonical_ids(self):
        _, record, roots = supplemental.registry(supplemental.REPO, "r3-08-alternative-gwin-prime-power")
        self.assertEqual(len(roots), 3)
        self.assertEqual({row["id"] for row in roots}, {f"R3-08-ALT.0{i}" for i in range(1, 4)})
        self.assertEqual({row["archived_proposal_id"] for row in roots}, {f"R3-08.0{i}" for i in range(1, 4)})
        self.assertEqual(len(self.registry["roots"]), 90)
        self.assertTrue(all(not row["proof_acceptance"] for row in roots))
        altered = copy.deepcopy(record)
        altered["checked_donor_tree"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "alternative GWIN original donor tree"):
            supplemental.authenticate_alternative_gwin_source(altered, supplemental.REPO)

    def test_alternative_gwin_project_origins_are_closed_on_all_four_channels(self):
        _, _, rows = supplemental.registry(supplemental.REPO, "r3-08-alternative-gwin-prime-power")
        row = rows[0]
        channels = ("type_refs", "value_refs", "structural_refs", "instance_refs")
        q = SimpleNamespace(CHANNELS=channels, STANDARD={"Mathlib"}, checks=SimpleNamespace(FORBIDDEN=set()))

        def node(name, module, refs=()):
            return {"name": name, "module": module, "type_refs": [], "value_refs": list(refs),
                    "structural_refs": [], "instance_refs": []}

        with tempfile.TemporaryDirectory() as temp:
            graph = Path(temp) / "closure.jsonl"
            required, origin = next(iter(row["dependency_policy"]["required_origins"].items()))
            root = node(row["root"], row["module"], (required,))
            supplier = node(required, origin)
            graph.write_text("\n".join(json.dumps(item) for item in (root, supplier)) + "\n", encoding="utf-8")
            self.assertEqual(supplemental.per_root_policy(q, graph, [row])[row["id"]]["reachable"], 2)
            outsider = node("Other.input", "Zeta23.Step4Compression.Other")
            root["structural_refs"] = root["instance_refs"] = [outsider["name"]]
            graph.write_text("\n".join(json.dumps(item) for item in (root, supplier, outsider)) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "unregistered project origin: Other.input"):
                supplemental.per_root_policy(q, graph, [row])

    def test_selected_terminal_inherits_strict_completion_and_binds_selector(self):
        repo = supplemental.REPO
        _, _, completion = supplemental.registry(repo, "r3-actual-selected-endpoint-completion")
        _, record, (terminal,) = supplemental.registry(repo, "r3-actual-selected-endpoint-terminal")
        aggregate, = (r for r in completion if r["id"] == "R3-SELECTED-COMPLETION.02")
        base, policy = aggregate["dependency_policy"], terminal["dependency_policy"]
        self.assertEqual(len(policy["required_origins"]), 44)
        self.assertEqual({name: policy["required_origins"][name] for name in base["required_origins"]},
                         base["required_origins"])
        self.assertLessEqual(set(base["forbidden_exact_additions"]), set(policy["forbidden_exact_additions"]))
        self.assertIn("Data.IsMarked.hasType_prod_markOperator_pow", policy["forbidden_exact_additions"])
        self.assertIn("Zeta23Arithmetic.Research.Step4Compression.Common.retained_selector",
                      policy["forbidden_exact_additions"])
        self.assertIn(aggregate["root"], policy["required_actual_inputs"])
        self.assertFalse(terminal["proof_acceptance"])
        _, guard = supplemental.terminal_guard(repo, terminal)
        self.assertTrue(guard.startswith("import " + terminal["module"] + "\n"))
        self.assertIn("let target := `" + terminal["root"], guard)
        self.assertIn("Meta.isDefEq c.type stock", guard)
        self.assertIn("pre-existing unconditional RH used via", guard)
        sources = record["selected_origin_source_bindings"]
        stock = {"project_source_sha256": {"project-sources/" + path: source["sha256"]
                                           for path, source in sources.items()}}
        supplemental.check_selected_stage_bindings(record, stock)
        selector = "Zeta23Arithmetic/Research/Step4Compression/Continuation/M51M50Handoff.lean"
        stock["project_source_sha256"]["project-sources/" + selector] = "0" * 64
        with self.assertRaisesRegex(ValueError, "different required origin source.+M51M50Handoff.lean"):
            supplemental.check_selected_stage_bindings(record, stock)

    def test_universal_terminal_cut_binds_exactly_the_rh_root(self):
        repo = supplemental.REPO
        _, _, rows = supplemental.registry(repo, "r3-s4-whole-source-terminal")
        identity = supplemental.TERMINAL_ROOTS[supplemental.S4_DISCOUNTED_TERMINAL_SCHEMA]
        terminal, = (row for row in rows if (row["module"], row["root"]) == identity)
        _, guard = supplemental.terminal_guard(repo, terminal)
        self.assertIn("let target := `" + terminal["root"], guard)
        self.assertIn("pre-existing unconditional RH used via", guard)
        receiver = next(row for row in rows if row != terminal)
        with self.assertRaisesRegex(ValueError, "wrong terminal audit root or module"):
            supplemental.terminal_guard(repo, receiver)

    def test_requirement_cannot_be_paid_by_other_root(self):
        rows = [
            {"id": "test1", "root": "Selected.cert", "dependency_policy": {
                "required_actual_inputs": ["Actual.required"],
                "required_origins": {"Actual.required": "Actual.Original"},
            }},
            {"id": "test2", "root": "Other.cert", "dependency_policy": {}},
        ]
        channels = ("type_refs", "value_refs", "structural_refs", "instance_refs")
        q = SimpleNamespace(CHANNELS=channels)

        def node(name, module, refs):
            return {"name": name, "module": module, "type_refs": [], "value_refs": refs,
                    "structural_refs": [], "instance_refs": []}

        with tempfile.TemporaryDirectory() as temp:
            graph = Path(temp) / "closure.jsonl"

            def write(nodes):
                graph.write_text("".join(json.dumps(node) + "\n" for node in nodes), encoding="utf-8")

            a = node("Selected.cert", "Selected.Scope", [])
            b = node("Other.cert", "Other.Scope", ["Actual.required"])
            c = node("Actual.required", "Actual.Original", [])
            write([a, b, c])
            with self.assertRaisesRegex(ValueError, "test1 misses"):
                supplemental.per_root_policy(q, graph, rows)
            a["value_refs"].append("Actual.required")
            write([a, b, c])
            self.assertEqual(supplemental.per_root_policy(q, graph, rows)["test1"]["reachable"], 2)
            c["module"] = "Actual.Alternate"
            write([a, b, c])
            with self.assertRaisesRegex(ValueError, "wrong origin"):
                supplemental.per_root_policy(q, graph, rows)


if __name__ == "__main__":
    unittest.main()
