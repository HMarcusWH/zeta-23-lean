#!/usr/bin/env python3
"""Exercise the exact PR activation against a local commit history."""

import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import supplemental


class CampaignActivationTest(unittest.TestCase):
    def test_reviewed_successor_activates_every_compact_comparison(self):
        reviewed_full_campaigns = {
            "0ef9bda1fd0ea8c3793f1f35e28b36e6dab517ee",
            "04ee6d591b63a7fc11d948e1fa32c10ea5fdfa61",
        }
        if not supplemental.ACTIVATION.is_file():
            self.skipTest("no active campaign")
        marker = json.loads(supplemental.ACTIVATION.read_bytes())
        predecessor = marker["reviewed_predecessor"]
        if predecessor not in reviewed_full_campaigns:
            self.skipTest("a different campaign may request a subset")

        repo = supplemental.REPO
        r2 = supplemental.r2_successor_registry(repo)
        donor = supplemental.donor_registry(repo)
        central = [supplemental.central_registry(schema, repo)[1] for schema in supplemental.CENTRAL]
        scopes = {}
        for group, counts in (([r2], (15, 61)), ([donor], (35, 90)), (central, (9, 23))):
            self.assertEqual((sum(len(r["scopes"]) for r in group),
                              sum(len(r["roots"]) for r in group)), counts)
            for record in group:
                for name, entry in record["scopes"].items():
                    self.assertNotIn(name, scopes)
                    scopes[name] = [row for row in record["roots"] if row["scope"] == name]
                    self.assertEqual([row["id"] for row in scopes[name]], entry["root_ids"], name)

        active = supplemental.activation_scopes(
            marker, scopes, predecessor, schema=supplemental.MIXED_ACTIVATION_SCHEMA,
            digest=supplemental.MIXED_REGISTRY_DIGESTS)
        self.assertCountEqual(active, scopes.keys())
        self.assertEqual(len(active), 59)
        rows = [row for name in active for row in scopes[name]]
        self.assertEqual(len(rows), 174)
        for field in ("id", "root", "expected"):
            self.assertEqual(len({row[field] for row in rows}), 174, field)

    def test_synchronize_requires_a_new_exact_marker(self):
        q = supplemental.route_driver()
        scopes = ("test-first", "test-second")
        with tempfile.TemporaryDirectory() as work:
            repo = Path(work).resolve()
            marker = repo / "ROUND3_ACTIVE_SCOPES.json"
            other = repo / "proof.lean"
            q.git(repo, "init", "-q")
            q.git(repo, "config", "user.name", "Campaign routing test")
            q.git(repo, "config", "user.email", "campaign-routing@example.invalid")
            q.git(repo, "config", "core.autocrlf", "false")

            def commit(label, path):
                q.git(repo, "add", "--", path.name)
                q.git(repo, "commit", "-qm", label)
                return q.git(repo, "rev-parse", "HEAD").decode().strip()

            other.write_bytes(b"first\n")
            base = commit("reviewed source", other)
            other.write_bytes(b"second\n")
            before = commit("reviewed proof source", other)
            request = SimpleNamespace(repo=repo, head=before, previous_head=base)
            self.maxDiff = None
            with patch.object(supplemental, "ACTIVATION", marker), patch.dict(os.environ):
                os.environ.pop("STEP4_SOURCE_SHA", None)
                self.assertEqual(supplemental.pull_request_plan(request, scopes), ([], None))
                marker_data = {"schema": supplemental.ACTIVATION_SCHEMA,
                               "registry_sha256": supplemental.REGISTRY_SHA256,
                               "reviewed_predecessor": before, "scopes": list(scopes)}
                marker.write_bytes(json.dumps(marker_data).encode())
                with self.assertRaisesRegex(ValueError, "source checkout is dirty"):
                    supplemental.pull_request_plan(request, scopes)
                active = commit("start one campaign", marker)
                request.head, request.previous_head = active, before
                selection, receipt = supplemental.pull_request_plan(request, scopes)
                self.assertEqual(selection, list(scopes))
                self.assertEqual(receipt["head"], active)
                self.assertEqual(receipt["reviewed_predecessor"], before)
                other.write_bytes(b"third\n")
                request.head, request.previous_head = commit("unrelated successor", other), active
                self.assertEqual(supplemental.pull_request_plan(request, scopes), ([], None))
                marker.write_bytes(json.dumps({**marker_data, "scopes": ["test-second"]}).encode())
                request.previous_head = request.head
                request.head = commit("stale activation", marker)
                with self.assertRaisesRegex(ValueError, "reviewed predecessor and registry"):
                    supplemental.pull_request_plan(request, scopes)

                r2_name = "s2-endpoint-generic"
                r2_registry = {"scopes": {r2_name: {}}}
                mixed = {"schema": supplemental.MIXED_ACTIVATION_SCHEMA,
                         "registry_sha256": supplemental.MIXED_REGISTRY_DIGESTS,
                         "reviewed_predecessor": request.head,
                         "scopes": [r2_name, "test-first"]}
                marker.write_bytes(json.dumps(mixed).encode())
                request.previous_head = request.head
                request.head = commit("activate both exact compact registries", marker)
                with patch.object(supplemental, "r2_successor_registry", return_value=r2_registry):
                    selection, receipt = supplemental.pull_request_plan(request, scopes)
                    self.assertEqual(selection, mixed["scopes"])
                    self.assertEqual(receipt["campaign"], supplemental.MIXED_CAMPAIGN)
                    self.assertEqual(receipt["head"], request.head)
                    request.previous_head = request.head
                    marker.write_bytes(json.dumps({**mixed, "reviewed_predecessor": request.previous_head,
                                                  "scopes": ["test-second"]}).encode())
                    request.head = commit("mixed marker without a Round 2 scope", marker)
                    with self.assertRaisesRegex(ValueError, "scopes from both registries"):
                        supplemental.pull_request_plan(request, scopes)

    def test_activation_rejects_duplicate_or_unknown_scopes(self):
        predecessor = "1" * 40
        record = {"schema": supplemental.ACTIVATION_SCHEMA,
                  "registry_sha256": supplemental.REGISTRY_SHA256,
                  "reviewed_predecessor": predecessor}
        for invalid in ([], ["all"], ["actual", "actual"], ["held"], [1]):
            with self.subTest(scopes=invalid), self.assertRaisesRegex(ValueError, "exact registered scope"):
                supplemental.activation_scopes({**record, "scopes": invalid}, ("actual",), predecessor)

    def test_mixed_plan_retains_scope_digests_and_specialized_s3_route(self):
        r2_name, s3_name = "s2-endpoint-generic", "r3-s3-actual7"
        r3_scope = {"execution_path": "DELIVERED_S3_ACTUAL7"}
        with tempfile.TemporaryDirectory() as work:
            repo = Path(work).resolve()
            args = SimpleNamespace(repo=repo, previous_head="1" * 40, scope=None, out=repo / "matrix.json")
            registry = {"scopes": {s3_name: r3_scope}}
            with patch.object(supplemental, "CENTRAL", {}), \
                    patch.object(supplemental, "registry", return_value=(None, registry, None)), \
                    patch.object(supplemental, "pull_request_plan", return_value=(
                        [r2_name, s3_name], {"campaign": supplemental.MIXED_CAMPAIGN})):
                supplemental.matrix_plan(args)
            output = json.loads(args.out.read_bytes())
        self.assertEqual(output["campaign"], supplemental.MIXED_CAMPAIGN)
        self.assertEqual(output["registry_sha256"], supplemental.MIXED_REGISTRY_DIGESTS)
        self.assertEqual(output["registry_sha256_by_scope"],
                         {r2_name: supplemental.R2_SUCCESSOR_SHA256,
                          s3_name: supplemental.REGISTRY_SHA256})
        self.assertEqual(output["execution_routes"],
                         {r2_name: "EXISTING_SUPPLEMENTAL_DRIVER", s3_name: r3_scope["execution_path"]})
        self.assertFalse(output["proof_acceptance"])


if __name__ == "__main__":
    unittest.main()
