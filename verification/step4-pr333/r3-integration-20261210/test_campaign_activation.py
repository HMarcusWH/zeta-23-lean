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

    def test_activation_rejects_duplicate_or_unknown_scopes(self):
        predecessor = "1" * 40
        record = {"schema": supplemental.ACTIVATION_SCHEMA,
                  "registry_sha256": supplemental.REGISTRY_SHA256,
                  "reviewed_predecessor": predecessor}
        for invalid in ([], ["all"], ["actual", "actual"], ["held"], [1]):
            with self.subTest(scopes=invalid), self.assertRaisesRegex(ValueError, "exact registered scope"):
                supplemental.activation_scopes({**record, "scopes": invalid}, ("actual",), predecessor)


if __name__ == "__main__":
    unittest.main()
