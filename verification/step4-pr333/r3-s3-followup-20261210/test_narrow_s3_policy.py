#!/usr/bin/env python3
"""Meaningful controls for the narrow adapter; all graphs here are synthetic.

No Lean process or package/cache operation is invoked. All source edits in
negative tests use isolated temporary views, never the actual source checkout.
"""
from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
spec = importlib.util.spec_from_file_location("narrow_s3_adapter_controls", HERE / "narrow_s3_policy.py")
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
OLD_ROW = "Data.finrank_rows_ne_zero"
OLD_MODULE = "Zeta23Arithmetic.New.Filling.FillingTheorem"
STRONG = "Data.m43_actual_blocks_candidate"
ROW = "Data.m47_actual_positive_row_candidate"
KERNEL = "Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_kernel_rank_bound"


class NarrowS3Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = adapter.read_policy()
        cls.gate = adapter.load_existing_gate(REPO)
        cls.head = adapter.git(REPO, "rev-parse", "HEAD").decode().strip()
        cls.auth = adapter.authenticate_policy_sources(REPO, cls.head, cls.policy, HERE / "SOURCE_REVISIONS.json")
        cls.profiles = {p["id"]: p for p in cls.policy["per_root"] + cls.policy["conditional_retained_profiles"]}

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="s3-narrow-controls-")
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)

    def graph(self, ids):
        profiles = [self.profiles[uid] for uid in ids]
        names = {p["root"] for p in profiles}
        for profile in profiles:
            names.update(profile["expanded_required_reachable_declarations"])
        bindings = self.policy["origin_bindings"]
        nodes = {name: {"name": name, "module": bindings[name]["module"], "kind": "THEOREM",
                       **{channel: [] for channel in adapter.CHANNELS}} for name in names}
        for profile in profiles:
            nodes[profile["root"]]["value_refs"] = sorted(profile["expanded_required_reachable_declarations"])
        roots = [(p["root"], bindings[p["root"]]["module"]) for p in profiles]
        return nodes, roots

    def write_graph(self, nodes, roots):
        path = self.directory / "synthetic-real-exporter-format.jsonl"
        with path.open("w") as stream:
            for name in sorted(nodes):
                stream.write(json.dumps(nodes[name], sort_keys=True) + "\n")
            stream.write(json.dumps({"schema": "STEP4_DEPENDENCY_CLOSURE_V1", "count": len(nodes),
                                     "roots": [list(pair) for pair in roots]}, sort_keys=True) + "\n")
        return path

    def audit(self, nodes, roots, scope="s3-actual", base_policy=None):
        path = self.write_graph(nodes, roots)
        modules = sorted({row["module"] for row in nodes.values()})
        return adapter.audit_narrow_graph(self.gate, path, roots, modules, scope,
                                          self.policy, self.auth, base_policy)

    def original_accepts(self, nodes, roots, base_policy=None):
        path = self.write_graph(nodes, roots)
        modules = sorted({row["module"] for row in nodes.values()})
        result = self.gate.audit_graph(path, roots, modules, "s3-actual", base_policy)
        self.assertEqual(result["declarations"], len(nodes))

    def add_old_row(self, nodes, root, channel="value_refs"):
        nodes[OLD_ROW] = {"name": OLD_ROW, "module": OLD_MODULE, "kind": "THEOREM",
                          **{c: [] for c in adapter.CHANNELS}}
        nodes[root][channel] = sorted(set(nodes[root][channel]) | {OLD_ROW})
        if channel == "instance_refs":
            nodes[root]["type_refs"] = sorted(set(nodes[root]["type_refs"]) | {OLD_ROW})

    def test_valid_actual_two_root_graph_calls_existing_auditor(self):
        nodes, roots = self.graph(["R2-01.01", "R2-01.02"])
        with mock.patch.object(self.gate, "audit_graph", wraps=self.gate.audit_graph) as existing:
            result = self.audit(nodes, roots)
        existing.assert_called_once()
        self.assertEqual(result["status"], "PASS_NARROW_GRAPH_POLICY")
        self.assertEqual(len(result["profiles"]), 2)
        self.assertFalse(result["proof_acceptance"])

    def test_valid_generic_kernel_root(self):
        nodes, roots = self.graph(["R2-01.03"])
        result = self.audit(nodes, roots, "s3-kernel-rank")
        self.assertEqual(len(result["profiles"][0]["required_reachable_declarations"]), 2)
        self.assertNotIn("m47_good_image_rank", json.dumps(result))

    def test_valid_all_25_profiles_keep_conditional_retained_inputs(self):
        nodes, roots = self.graph(list(self.profiles))
        result = self.audit(nodes, roots)
        self.assertEqual(len(result["profiles"]), 25)
        self.assertIn("Data.integral_forms_long", nodes)
        conditional = [p for p in result["profiles"] if p["role"] == "CONDITIONAL_RETAINED_SUPPORT"]
        self.assertEqual(len(conditional), 2)
        self.assertTrue(all("Data.integral_forms_long" not in p["forbidden_declarations"] for p in conditional))

    def test_old_row_dependency_accepted_broadly_but_rejected_narrowly(self):
        nodes, roots = self.graph(["R2-01.01", "R2-01.02"])
        self.add_old_row(nodes, ROW)
        self.original_accepts(nodes, roots)
        with self.assertRaisesRegex(ValueError, "S3_NARROW_FORBIDDEN: R2-01.02 reaches Data.finrank_rows_ne_zero"):
            self.audit(nodes, roots)

    def test_wrong_root_required_input_is_rejected(self):
        nodes, roots = self.graph(["R2-01.01", "R2-01.02"])
        nodes[ROW]["value_refs"].remove(KERNEL)
        nodes[STRONG]["value_refs"] = sorted(set(nodes[STRONG]["value_refs"]) | {KERNEL})
        broad_policy = {"required_actual_inputs": [KERNEL]}
        self.original_accepts(nodes, roots, broad_policy)
        with self.assertRaisesRegex(ValueError, "S3_NARROW_REQUIRED: R2-01.02 missing .*m47_kernel_rank_bound"):
            self.audit(nodes, roots, base_policy=broad_policy)

    def test_wrong_intermediate_origin_is_rejected(self):
        nodes, roots = self.graph(["R2-01.01", "R2-01.02"])
        nodes[KERNEL]["module"] = OLD_MODULE
        broad_policy = {"required_actual_inputs": [KERNEL]}
        self.original_accepts(nodes, roots, broad_policy)
        with self.assertRaisesRegex(ValueError, "S3_NARROW_INTERMEDIATE_ORIGIN: R2-01.02 declaration .*m47_kernel_rank_bound"):
            self.audit(nodes, roots, base_policy=broad_policy)

    def test_all_four_exporter_channels_are_inspected(self):
        for channel in adapter.CHANNELS:
            with self.subTest(channel=channel):
                nodes, roots = self.graph(["R2-01.02"])
                self.add_old_row(nodes, ROW, channel)
                with self.assertRaisesRegex(ValueError, "S3_NARROW_FORBIDDEN"):
                    self.audit(nodes, roots)

    def test_missing_dependency_still_rejected_by_existing_auditor(self):
        nodes, roots = self.graph(["R2-01.03"])
        nodes[KERNEL]["value_refs"].append("DoesNotExist")
        nodes[KERNEL]["value_refs"].sort()
        with self.assertRaisesRegex(ValueError, "open dependency edge"):
            self.audit(nodes, roots)

    def test_unaccounted_instance_is_rejected_by_existing_auditor(self):
        nodes, roots = self.graph(["R2-01.03"])
        nodes[KERNEL]["instance_refs"] = ["UnaccountedInstance"]
        with self.assertRaisesRegex(ValueError, "unaccounted instance dependency"):
            self.audit(nodes, roots)

    def test_extra_unreachable_node_is_rejected_by_existing_auditor(self):
        nodes, roots = self.graph(["R2-01.03"])
        nodes["Unreachable"] = {"name": "Unreachable", "module": nodes[KERNEL]["module"],
                                "kind": "THEOREM", **{c: [] for c in adapter.CHANNELS}}
        with self.assertRaisesRegex(ValueError, "unrequested closure nodes"):
            self.audit(nodes, roots)

    def test_graph_change_during_original_audit_is_rejected(self):
        nodes, roots = self.graph(["R2-01.03"])
        path = self.write_graph(nodes, roots)
        original = self.gate.audit_graph
        def mutate(*args, **kwargs):
            result = original(*args, **kwargs)
            path.write_text(path.read_text() + "\n")
            return result
        with mock.patch.object(self.gate, "audit_graph", side_effect=mutate):
            with self.assertRaisesRegex(ValueError, "S3_NARROW_GRAPH_CHANGED"):
                adapter.audit_narrow_graph(self.gate, path, roots,
                    sorted({x["module"] for x in nodes.values()}), "s3-kernel-rank", self.policy, self.auth)

    def test_all_87_source_bindings_and_exact_repair_authenticated(self):
        self.assertEqual(self.auth["binding_count"], 87)
        self.assertEqual(self.auth["module_count"], 45)
        self.assertEqual(set(self.auth["bindings"]), set(self.policy["origin_bindings"]))
        repaired = self.auth["modules"][adapter.SOURCE_MATCH]
        self.assertEqual(repaired["blob"], adapter.SOURCE_MATCH_REPAIR["blob"])
        self.assertEqual(repaired["source_commit"], adapter.SOURCE_MATCH_REPAIR["source_commit"])
        for name, binding in self.policy["origin_bindings"].items():
            with self.subTest(declaration=name):
                actual = self.auth["bindings"][name]
                self.assertEqual(actual["assigned_blob"], binding["blob"])
                self.assertEqual(actual["assigned_sha256"], binding["sha256"])

    def test_repair_receipt_required_even_for_generic_scope(self):
        with self.assertRaisesRegex(ValueError, "S3_NARROW_UNREVIEWED_SOURCE_CHANGE: .*SourceMatch"):
            adapter.authenticate_policy_sources(REPO, self.head, self.policy)

    def test_arbitrary_revision_receipt_is_rejected(self):
        record = adapter.read_json(HERE / "SOURCE_REVISIONS.json")
        record["revisions"][0]["blob"] = "0" * 40
        path = self.directory / "wrong-revision.json"
        path.write_text(json.dumps(record))
        with self.assertRaisesRegex(ValueError, "S3_NARROW_SOURCE_REVISION: only the exact reviewed SourceMatch"):
            adapter.authenticate_policy_sources(REPO, self.head, self.policy, path)

    def private_source_view(self):
        # A temporary read-only git view shares existing objects, but every
        # worktree file is a private copy. No repository source is changed.
        view = self.directory / "source-view"
        view.mkdir()
        gitdir = adapter.git(REPO, "rev-parse", "--absolute-git-dir").decode().strip()
        (view / ".git").write_text("gitdir: " + gitdir + "\n")
        for module in self.auth["modules"].values():
            target = view / module["path"]
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((REPO / module["path"]).read_bytes())
        if "reviewed_m35_successor_evidence" in self.auth:
            target = view / adapter.M35_REVIEW
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((REPO / adapter.M35_REVIEW).read_bytes())
        return view

    def test_mutated_unused_bound_source_is_rejected(self):
        view = self.private_source_view()
        path = "Zeta23Arithmetic/Research/Step4Compression/S3/ProjectionGeometry.lean"
        (view / path).write_bytes((view / path).read_bytes() + b"\n-- unauthenticated source change\n")
        with self.assertRaisesRegex(ValueError, "S3_NARROW_WORKTREE_SOURCE:.*ProjectionGeometry"):
            adapter.authenticate_policy_sources(view, self.head, self.policy, HERE / "SOURCE_REVISIONS.json")

    def test_m35_cannot_be_authorized_by_the_original_caller_receipt(self):
        record = adapter.read_json(HERE / "SOURCE_REVISIONS.json")
        record["revisions"].append({**adapter.M35_RECEIVER_REPAIR, "source_commit": self.head})
        path = self.directory / "wrong-receipt.json"
        path.write_text(json.dumps(record))
        with self.assertRaisesRegex(ValueError, "only the exact reviewed SourceMatch"):
            adapter.authenticate_policy_sources(REPO, self.head, self.policy, path)

    def test_m35_successor_binds_exact_head_and_review_bytes(self):
        if "reviewed_m35_successor_evidence" not in self.auth:
            self.skipTest("historical source keeps original M35 bytes")
        source = self.auth["modules"][adapter.M35_RECEIVER]
        self.assertEqual(source["assigned_blob"], adapter.M35_RECEIVER_REPAIR["assigned_blob"])
        self.assertEqual(source["blob"], adapter.M35_RECEIVER_REPAIR["blob"])
        self.assertEqual(source["source_commit"], self.head)
        review = self.auth["reviewed_m35_successor_evidence"]
        self.assertEqual(review["blob"], adapter.M35_REVIEW_BLOB)
        self.assertEqual(review["paper_postimage"], adapter.M35_PAPER_REPAIR["blob"])
        self.assertEqual(review["trace_postimage"], source["blob"])
        self.assertFalse(review["proof_acceptance"])
        view = self.private_source_view()
        path = view / adapter.M35_REVIEW
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "S3_NARROW_M35_REVIEW: wrong repair evidence bytes"):
            adapter.authenticate_policy_sources(view, self.head, self.policy, HERE / "SOURCE_REVISIONS.json")

    def test_m35_rejects_a_changed_bridge_or_missing_ancestor(self):
        git = adapter.git
        path = adapter.M35_PAPER_REPAIR["path"]
        for command in (("rev-parse", adapter.M35_TRACE_PARENT + ":" + path),
                        ("show", "-s", "--format=%P", adapter.M35_TRACE_COMMIT),
                        ("merge-base", adapter.M35_TRACE_COMMIT, self.head)):
            def changed(repo, *args):
                if args == ("--no-replace-objects", *command):
                    return b"0" * 40
                return git(repo, *args)
            with self.subTest(command=command), mock.patch.object(adapter, "git", side_effect=changed):
                with self.assertRaisesRegex(ValueError, "trace normalization lacks reviewed history"):
                    adapter.reviewed_receiver_revision(REPO, self.head)

    def test_policy_file_change_is_rejected(self):
        path = self.directory / "changed-policy.json"
        path.write_bytes((HERE / "S3_NARROW_POLICY.json").read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "S3_NARROW_POLICY_IDENTITY"):
            adapter.read_policy(path)

    def test_decoded_policy_weakening_is_rejected(self):
        weakened = copy.deepcopy(self.policy)
        weakened["per_root"][1]["expanded_required_reachable_declarations"] = []
        with self.assertRaisesRegex(ValueError, "S3_NARROW_POLICY_IDENTITY"):
            adapter.authenticate_policy_sources(REPO, self.head, weakened, HERE / "SOURCE_REVISIONS.json")

    def test_no_graph_acceptance_without_source_authentication(self):
        nodes, roots = self.graph(["R2-01.03"])
        path = self.write_graph(nodes, roots)
        with self.assertRaisesRegex(ValueError, "S3_NARROW_SOURCE_AUTH_REQUIRED"):
            adapter.audit_narrow_graph(self.gate, path, roots,
                sorted({x["module"] for x in nodes.values()}), "s3-kernel-rank", self.policy, {})


if __name__ == "__main__":
    unittest.main(verbosity=2)
