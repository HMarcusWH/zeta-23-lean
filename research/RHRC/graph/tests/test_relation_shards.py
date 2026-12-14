from __future__ import annotations

import json
import random
import subprocess
import tempfile
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

GRAPH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GRAPH))
sys.path.insert(0, str(GRAPH.parent / "tools"))

import build  # noqa: E402
import materialize_derived_state as materialize  # noqa: E402
import validate  # noqa: E402


def synthetic_relations(count: int) -> list[dict]:
    rows = [
        build.relation("USES_CONSTANT", f"rh:decl:A{i}", f"rh:decl:B{i % 7}", "LEAN_ENV_EXACT")
        for i in range(count)
    ]
    random.Random(285).shuffle(rows)
    return rows


class RelationShardLayoutTests(unittest.TestCase):
    def test_shard_paths_are_fixed_declared_and_built_by_graph_build(self):
        self.assertEqual(len(build.RELATION_SHARD_PATHS), 16)
        self.assertEqual(build.RELATION_SHARD_PATHS, sorted(build.RELATION_SHARD_PATHS))
        self.assertEqual(len(set(build.RELATION_SHARD_PATHS)), 16)
        for path in build.RELATION_SHARD_PATHS:
            self.assertTrue(path.startswith(build.RELATION_SHARD_DIR + "/relations-"))
            self.assertIn(path, build.DECLARED_GENERATED_PRODUCTS)
            self.assertEqual(
                build.GENERATED_PRODUCT_PRODUCER[path], "research/RHRC/graph/build.py"
            )
        self.assertNotIn(build.LEGACY_RELATIONS_PATH, build.ALL_DECLARED_GENERATED_PRODUCTS)

    def test_concatenated_shards_equal_single_sorted_stream(self):
        rows = synthetic_relations(500)
        shards = build.render_relation_shards(rows)
        self.assertEqual(list(shards), build.RELATION_SHARD_PATHS)
        self.assertEqual(b"".join(shards.values()), build._jsonl(rows))

    def test_every_shard_is_emitted_even_when_empty(self):
        shards = build.render_relation_shards(synthetic_relations(3))
        self.assertEqual(list(shards), build.RELATION_SHARD_PATHS)
        self.assertIn(b"", shards.values())

    def test_rows_land_in_the_shard_named_by_their_id(self):
        shards = build.render_relation_shards(synthetic_relations(200))
        parsed = [
            (path, validate.parse_jsonl(data.decode("utf-8"), path)) for path, data in shards.items()
        ]
        self.assertEqual(validate.relation_shard_row_errors(parsed), [])

    def test_malformed_relation_ids_are_rejected(self):
        good = build.relation("CONTAINS", "rh:a", "rh:b", "GIT_EXACT")["id"]
        self.assertEqual(build.relation_shard_key(good), good[len("rh:rel:")])
        for bad in ("rh:rel:", "rh:rel:" + "A" * 64, "rh:rel:" + "0" * 63, "rh:node:" + "0" * 64):
            with self.assertRaises(RuntimeError):
                build.relation_shard_key(bad)

    def test_row_check_rejects_misplaced_and_unordered_rows(self):
        rows = synthetic_relations(64)
        by_key: dict[str, list[dict]] = {key: [] for key in build.RELATION_SHARD_KEYS}
        for row in sorted(rows, key=lambda r: r["id"]):
            by_key[build.relation_shard_key(row["id"])].append(row)
        nonempty = next(key for key in build.RELATION_SHARD_KEYS if len(by_key[key]) >= 2)
        other = next(key for key in build.RELATION_SHARD_KEYS if key != nonempty)

        misplaced = {key: list(value) for key, value in by_key.items()}
        misplaced[other] = misplaced[other] + [misplaced[nonempty][0]]
        shards = [(path, misplaced[key]) for key, path in zip(build.RELATION_SHARD_KEYS, build.RELATION_SHARD_PATHS)]
        self.assertTrue(
            any("does not belong to shard" in e for e in validate.relation_shard_row_errors(shards))
        )

        unordered = {key: list(value) for key, value in by_key.items()}
        unordered[nonempty] = list(reversed(unordered[nonempty]))
        shards = [(path, unordered[key]) for key, path in zip(build.RELATION_SHARD_KEYS, build.RELATION_SHARD_PATHS)]
        self.assertTrue(
            any("not strictly increasing" in e for e in validate.relation_shard_row_errors(shards))
        )


class GraphPipelineTests(unittest.TestCase):
    def test_record_producer_reports_compiler_boundary_modules(self):
        # Exercise the complete report producer with two registered roots.  A
        # helper-only inventory test cannot catch a broken summary reference.
        claims = [{"id": name, "status": "PROVED_UNCONDITIONAL"} for name in ("A", "B")]
        bindings = [{"id": name, "theorem": "Zeta23." + name, "source": "Zeta23.lean"}
                    for name in ("A", "B")]
        configs = {
            build.CLAIM_REGISTRY: {"claims": claims},
            build.ROUTE_REGISTRY: {"routes": []},
            build.PROMOTED_BINDINGS: {"bindings": []},
            build.REGISTERED_BINDINGS: {"bindings": bindings},
            build.SEMANTIC_CLOSURE_CONFIG: {
                "schema_version": "RHKG-final-semantic-closure-config-1.0",
                "terminal_claim": "RH_OPEN", "graph_theorem_promotion": False,
                "standalone_module_roles": {},
            },
            build.DEPENDENCY_FARMING_COHORTS: {
                "schema_version": "RHKG-phase2c-farming-cohorts-0.5",
                "explicit_cohorts": [{"id": "PAIR", "claim_ids": ["A", "B"]}],
            },
            build.DEPENDENCY_QUOTIENT_CONFIG: {
                "schema_version": "RHKG-phase2d-kernel-quotient-config-0.6",
                "terminal_claim": "RH_OPEN", "graph_theorem_promotion": False,
                "target_cohort_id": "PAIR",
                "members": [{"label": name, "claim_id": name} for name in ("A", "B")],
                "semantics": {
                    "root_inclusion": False, "external_dependencies_in_atoms": False,
                    "edge_direction": "source declaration -> compiler-reported used constant",
                },
                "containment_probe": {"subset_claim_id": "A", "superset_claim_id": "B"},
            },
        }
        source = {
            "id": build.file_id("Zeta23.lean"), "type": "RepositoryFile",
            "path": "Zeta23.lean", "file_class": "LEAN_SOURCE", "trust_zone": "FORMAL",
            "source_locator": "Zeta23.lean", "generated_product": False, "git_blob": None,
        }
        modules = [{
            "id": build.module_id("Zeta23"), "type": "LeanModule", "module": "Zeta23",
            "repository_scope": "LOCAL", "path": "Zeta23.lean",
            "file_id": source["id"], "trust_zone": source["trust_zone"],
        }, {
            "id": build.module_id("Mathlib.Imported"), "type": "LeanModule",
            "module": "Mathlib.Imported", "repository_scope": "EXTERNAL",
            "authority_role": "EXPLICIT_EXTERNAL_IMPORT_TARGET",
        }]
        external_modules = ["Mathlib.HiddenB", "Mathlib.Imported", "Mathlib.HiddenA", "Mathlib.HiddenB"]
        receipt = [{
            "declaration": "External." + str(i), "module": module,
            "repository_scope": "EXTERNAL", "graph_role": "EXTERNAL_BOUNDARY",
            "declaration_kind": "THEOREM", "private_or_internal": False, "dependencies": [],
        } for i, module in enumerate(external_modules)]
        receipt.extend({
            "declaration": binding["theorem"], "module": "Zeta23", "repository_scope": "LOCAL",
            "graph_role": "REGISTERED_CLAIM_ROOT", "declaration_kind": "THEOREM",
            "private_or_internal": False,
            "dependencies": [{"constant": "External." + str(i), "used_in_type": True,
                              "used_in_value": False, "used_in_structure": False}
                             for i in range(len(external_modules))],
        } for binding in bindings)
        receipt[-1]["dependencies"].append({
            "constant": "Zeta23.A", "used_in_type": True,
            "used_in_value": False, "used_in_structure": False,
        })
        inventory = ({"Zeta23.lean": source}, {"Zeta23": "Zeta23.lean"}, modules,
                     {"Zeta23": ["Mathlib.Imported"]}, {"Mathlib.Imported"}, [])
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for path, data in configs.items():
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(json.dumps(data), encoding="utf-8")
            with patch.object(build, "REPO", root), patch.object(
                build, "load_compiler_dependency_receipt", return_value=receipt
            ):
                records = build.build_records([source], inventory)
                self.assertEqual(build.build_records([source], inventory), records)
        report = records["unresolved"]
        self.assertEqual(report["compiler_external_boundary_modules"],
                         ["Mathlib.HiddenA", "Mathlib.HiddenB", "Mathlib.Imported"])
        self.assertEqual(report["external_import_targets"], ["Mathlib.Imported"])
        self.assertEqual(report["claim_firewall"], "RH_OPEN")
        self.assertEqual(len(modules), 2)
        produced = {row["module"]: row for row in records["lean_modules"]}
        self.assertEqual(produced["Mathlib.Imported"]["authority_role"],
                         "EXPLICIT_EXTERNAL_IMPORT_TARGET")
        self.assertEqual(produced["Mathlib.HiddenA"]["authority_role"],
                         "COMPILER_EXTERNAL_BOUNDARY_MODULE")
        self.assertEqual(records["coverage"]["external_lean_module_count"], 3)

    def test_compiler_boundary_inventory_preserves_explicit_import_authority(self):
        source = [{"module": "Mathlib.Imported", "repository_scope": "EXTERNAL",
                   "authority_role": "EXPLICIT_EXTERNAL_IMPORT_TARGET"}]
        receipt = [{"module": name, "repository_scope": scope} for name, scope in (
            ("Mathlib.HiddenB", "EXTERNAL"), ("Mathlib.Imported", "EXTERNAL"),
            ("Mathlib.HiddenA", "EXTERNAL"), ("Mathlib.HiddenB", "EXTERNAL"),
            ("Zeta23.Local", "LOCAL"))]
        modules = build.module_inventory_with_compiler(source, receipt)
        self.assertEqual(len(source), 1)
        self.assertEqual([m["module"] for m in modules],
                         ["Mathlib.Imported", "Mathlib.HiddenA", "Mathlib.HiddenB"])
        self.assertEqual(modules[0]["authority_role"], "EXPLICIT_EXTERNAL_IMPORT_TARGET")
        self.assertTrue(all(m["authority_role"] == "COMPILER_EXTERNAL_BOUNDARY_MODULE"
                            for m in modules[1:]))
        self.assertEqual(build.module_inventory_with_compiler(modules, receipt), modules)

    def test_input_check_accepts_produced_boundary_modules_and_rejects_stale_ones(self):
        file_path = "research/RHRC/graph/generated/repository_files.jsonl"
        module_path = "research/RHRC/graph/generated/lean_modules.jsonl"
        files = [{"id": "rh:file:fixture"}]
        inventory = ({}, {}, [], {}, set(), [])
        receipt = [{"module": "Mathlib.Hidden", "repository_scope": "EXTERNAL"}]
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / file_path).parent.mkdir(parents=True)
            (root / file_path).write_bytes(build._jsonl(files))
            modules = build.module_inventory_with_compiler(inventory[2], receipt)
            (root / module_path).write_bytes(build._jsonl(modules))
            with patch.object(build, "REPO", root), patch.object(
                build, "ALL_DECLARED_GENERATED_PRODUCTS", [file_path, module_path]
            ), patch.object(build, "inventory_errors", return_value=[]), patch.object(
                build, "repository_inventory", return_value=files
            ), patch.object(build, "source_inventory", return_value=inventory), patch.object(
                build, "load_compiler_dependency_receipt", return_value=receipt
            ):
                self.assertEqual(build.check_inputs(), ([], files, inventory))
                self.assertEqual(inventory[2], [])
                (root / module_path).write_bytes(b"")
                self.assertEqual(build.check_inputs()[0], ["stale generated output: " + module_path])

    def test_batch_hash_preserves_order_filters_and_unstaged_changes(self):
        with tempfile.TemporaryDirectory() as d, patch.object(build, "REPO", Path(d)):
            repo = Path(d)

            def git(*args):
                return subprocess.check_output(["git", *args], cwd=repo).decode().strip()

            git("init", "--quiet")
            git("config", "filter.test.clean", "sed s/local/canonical/g")
            (repo / ".gitattributes").write_text("*.filtered filter=test\n")
            paths = ["space sign", "-dash", "a\tb", "line\nbreak", "a.filtered"]
            for path in paths:
                (repo / path).write_text("local" + path)
            git("add", "--", *paths)
            expected = {p: git("hash-object", "--", p) for p in paths}
            self.assertNotEqual(expected["a.filtered"], git("hash-object", "--no-filters", "a.filtered"))
            self.assertEqual(build.worktree_blobs(paths), expected)
            (repo / paths[0]).write_text("unstaged")
            self.assertNotEqual(build.worktree_blobs(paths)[paths[0]], expected[paths[0]])
            (repo / paths[0]).unlink()
            with self.assertRaises(subprocess.CalledProcessError):
                build.worktree_blobs(paths)

    def test_schema_dispatch_matches_exhaustive_on_malformed_and_ambiguous_tags(self):
        schema = json.loads(validate.GRAPH_SCHEMA.read_text())
        relation = synthetic_relations(1)[0]
        for test_schema in (schema, {**schema, "oneOf": schema["oneOf"] * 2}):
            dispatch = validate.schema_validator(test_schema)
            for value in (relation, {}, None, {"type": []}, {"type": "future"},
                          {**relation, "source": 13}, {"type": "Relation", "id": None}):
                self.assertEqual(dispatch(value), validate.validate_schema_value(value, test_schema, test_schema))

    def test_transaction_restores_all_targets_and_auxiliary_files(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            targets = [root / name / "generated" for name in ("graph", "ool", "extra")]
            for target in targets[:2]:
                target.mkdir(parents=True)
                (target / "active").write_bytes(b"old")
                (target / "history").write_bytes(b"history")

            def interrupted():
                for target in targets[:2]:
                    self.assertFalse((target / "active").exists())
                    self.assertEqual((target / "history").read_bytes(), b"history")
                    (target / "active").write_bytes(b"partial")
                    (target / "history").write_bytes(b"damaged")
                targets[2].mkdir(parents=True)
                raise RuntimeError("injected generator failure")

            with patch.object(materialize, "ROOT", root), patch.object(
                materialize, "GENERATED_TARGETS", targets
            ), patch.object(
                materialize, "_generated_products", return_value={t / "active" for t in targets}
            ), patch.object(materialize, "_materialize_impl", interrupted):
                with self.assertRaisesRegex(RuntimeError, "injected generator failure"):
                    materialize.materialize()
            self.assertFalse(targets[2].exists())
            self.assertFalse((root / ".rhrc-materialization").exists())
            for target in targets[:2]:
                self.assertEqual((target / "active").read_bytes(), b"old")
                self.assertEqual((target / "history").read_bytes(), b"history")


if __name__ == "__main__":
    unittest.main()
