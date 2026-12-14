#!/usr/bin/env python3
"""Controls for proposal authentication, without editing any repository input."""
import argparse
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock

import validate as v


class ProposalControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = v.load_manifest()
        cls.git = v.GitReader(ARGS.source_repo, ARGS.history_repo)
        cls.record = v.validate(ARGS.source_repo, ARGS.fixture_root, history_repo=ARGS.history_repo)

    def temp(self):
        t = tempfile.TemporaryDirectory(prefix="r3-gwin-gamma-controls-")
        self.addCleanup(t.cleanup)
        return Path(t.name)

    def proposed_copy(self):
        return Path(shutil.copytree(v.HERE, self.temp() / "proposal"))

    def live_copy(self):
        root = self.temp() / "live"
        for row in self.m["policy_inputs"] + self.m["candidate_sources"] + self.m["fixtures"]:
            path = root / row["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(v.read_regular(ARGS.fixture_root, row["path"]))
        return root

    def rejected(self, message, callable_, *args, **kwargs):
        with self.assertRaisesRegex(v.ProvenanceError, message):
            callable_(*args, **kwargs)

    def transform(self, fixture=0, step=0):
        f = self.m["fixtures"][fixture]
        r = copy.deepcopy(f["repairs"][step])
        before = self.git.file(r["published_parent"], f["path"])
        return f, r, before

    def check_transition(self, f, r, before, proposal=None):
        return v.transition(self.git, f["path"], r, before, proposal or v.HERE)

    def test_exact_five_fixture_proposal_has_no_acceptance(self):
        r = self.record
        self.assertEqual(r["schema"], "R3_GWIN_PROPOSED_AUTHENTICATED_SUCCESSOR_SCOPE_V1")
        self.assertEqual(r["status"], "PROPOSAL_SOURCE_VALIDATED")
        self.assertEqual(len(r["scope_snapshot"]["roots"]), 7)
        self.assertEqual(len(r["successor_provenance"]), 5)
        self.assertEqual(sum(len(x["repairs"]) for x in r["successor_provenance"]), 5)
        self.assertTrue(r["central_adoption_required"])
        self.assertFalse(r["proof_acceptance"])
        self.assertFalse(r["canonical_admission"])
        self.assertFalse(r["independent_supplier_admitted"])
        self.assertFalse(r["central_guard_bypassed"])
        self.assertFalse(r["central_qualifier_modified"])
        self.assertEqual(r["stock_lean"], "NOT_RUN")

    def test_original_scope_is_preserved_including_all_freezes(self):
        original = json.loads(v.read_regular(ARGS.fixture_root, self.m["scope_registry_path"]))
        self.assertEqual(self.record["scope_snapshot"], original["scopes"]["gwin-original"])
        self.assertEqual(len(self.record["central_freeze_equality"]["mismatch_paths"]), 4)

    def test_unchanged_additional_weighted_is_a_real_control(self):
        f = self.m["fixtures"][1]
        self.assertTrue(f["path"].endswith("AdditionalWeightedExpected.lean"))
        self.assertEqual(f["repairs"], [])
        self.assertEqual(f["original"], f["current"])
        self.assertEqual(self.git.file(f["original_freeze"], f["path"]),
                         v.read_regular(ARGS.fixture_root, f["path"]))

    def test_weighted_preserves_both_ordered_published_repairs(self):
        f = self.m["fixtures"][0]
        self.assertEqual([x["published_commit"] for x in f["repairs"]],
                         ["6b2e219f8984022e64e4c7126b36cc64a80ae158",
                          "46e3063f8931354e04540e227074ed683371cc70"])
        self.assertEqual(f["repairs"][0]["postimage"], f["repairs"][1]["preimage"])

    def test_composed_history_retains_exact_ordered_integration_seals(self):
        history = self.record["validated_integration_merge_history"]
        self.assertEqual(len(history), 18)
        if any(history.values()):
            for row in self.m["policy_inputs"] + self.m["candidate_sources"]:
                self.assertEqual(history[row["path"]], [v.PUBLICATION_SEAL, v.ROUND3_DONOR_SEAL])
            for row in self.m["fixtures"]:
                self.assertEqual(history[row["path"]], [v.R2_BINDING_SEAL, v.PUBLICATION_SEAL])

    def test_composed_history_rejects_reordered_and_extra_seals(self):
        reader = Mock()
        row = self.m["policy_inputs"][0]
        for observed in ([v.ROUND3_DONOR_SEAL, v.PUBLICATION_SEAL],
                         [v.PUBLICATION_SEAL, v.ROUND3_DONOR_SEAL, "a" * 40]):
            reader.path_history.return_value = observed
            self.rejected("extra/unapproved or reordered repair history", v.reviewed_source_history,
                          reader, self.m["source_snapshot_commit"], "b" * 40, row["path"],
                          row["source_snapshot"])
        reader.ancestor.assert_not_called()

    def test_composed_history_rejects_content_change_at_named_merge(self):
        reader = Mock()
        reader.path_history.return_value = [v.PUBLICATION_SEAL, v.ROUND3_DONOR_SEAL]
        tree, first_parent, _ = v.INTEGRATION_SEALS[v.PUBLICATION_SEAL]
        reader.commit.return_value = {"tree": tree, "parents": [first_parent, "a" * 40]}
        before = b"inherited content\n"
        reader.file.side_effect = [before, b"changed content\n"]
        self.rejected("integration merge changed protected bytes", v.reviewed_source_history,
                      reader, self.m["source_snapshot_commit"], "b" * 40,
                      self.m["qualifier_path"], v.identity(before))

    def test_manifest_unknown_swap_is_rejected(self):
        proposal = self.proposed_copy()
        m = copy.deepcopy(self.m)
        m["fixtures"][0]["repairs"][0]["operations"][0]["after"] = "open Real\n"
        (proposal / "manifest.json").write_text(json.dumps(m))
        self.rejected("approved exact proposal", v.load_manifest, proposal)

    def test_caller_cannot_inject_acceptance_flags(self):
        proposal = self.proposed_copy()
        m = copy.deepcopy(self.m)
        m["authority"]["proof_acceptance"] = True
        m["authority"]["central_adoption_required"] = False
        (proposal / "manifest.json").write_text(json.dumps(m))
        self.rejected("approved exact proposal", v.validate, ARGS.source_repo,
                      ARGS.fixture_root, history_repo=ARGS.history_repo, proposal_root=proposal)

    def test_live_candidate_modification_is_rejected(self):
        live = self.live_copy()
        path = live / self.m["candidate_sources"][0]["path"]
        path.write_bytes(path.read_bytes() + b"\n-- unapproved source change\n")
        self.rejected("live fixture-root source", v.validate, ARGS.source_repo, live,
                      history_repo=ARGS.history_repo)

    def test_live_fixture_extra_repair_is_rejected(self):
        live = self.live_copy()
        path = live / self.m["fixtures"][0]["path"]
        path.write_bytes(path.read_bytes().replace(b"GWIN01", b"GWIN99"))
        self.rejected("live fixture-root source", v.validate, ARGS.source_repo, live,
                      history_repo=ARGS.history_repo)

    def test_live_central_policy_modification_is_rejected(self):
        live = self.live_copy()
        path = live / self.m["qualifier_path"]
        path.write_bytes(path.read_bytes() + b"\n# unapproved policy change\n")
        self.rejected("live fixture-root source", v.validate, ARGS.source_repo, live,
                      history_repo=ARGS.history_repo)

    def test_original_snapshot_modification_is_rejected(self):
        proposal = self.proposed_copy()
        path = proposal / self.m["fixtures"][0]["original_snapshot"]
        path.write_bytes(path.read_bytes() + b"\n")
        self.rejected("original snapshot differs", v.validate, ARGS.source_repo, ARGS.fixture_root,
                      history_repo=ARGS.history_repo, proposal_root=proposal)

    def test_changed_published_snapshot_is_rejected(self):
        f, r, before = self.transform()
        proposal = self.proposed_copy()
        path = proposal / r["published_snapshot"]
        path.write_bytes(path.read_bytes() + b"\n")
        self.rejected("published snapshot differs", self.check_transition, f, r, before, proposal)

    def test_wrong_preimage_is_rejected_at_transition(self):
        f, r, before = self.transform()
        self.rejected("repair preimage", self.check_transition, f, r, before + b"\n")

    def test_wrong_preimage_occurrence_count_is_rejected(self):
        _, r, before = self.transform()
        before += r["operations"][0]["before"].encode()
        self.rejected("occurrence count differs", v.apply_exact, before, r["operations"], r["operations_sha256"])

    def test_changed_postimage_digest_is_rejected(self):
        f, r, before = self.transform()
        r["postimage"]["sha256"] = "0" * 64
        self.rejected("repair postimage", self.check_transition, f, r, before)

    def test_changed_postimage_blob_is_rejected(self):
        f, r, before = self.transform()
        r["postimage"]["git_blob"] = "0" * 40
        self.rejected("repair postimage", self.check_transition, f, r, before)

    def test_reordered_gamma_operations_are_rejected(self):
        _, r, before = self.transform(2)
        r["operations"].reverse()
        self.rejected("unknown or reordered", v.apply_exact, before, r["operations"], r["operations_sha256"])

    def test_unknown_repair_token_is_rejected(self):
        _, r, before = self.transform()
        r["operations"][0]["after"] += "open Nat\n"
        self.rejected("unknown or reordered", v.apply_exact, before, r["operations"], r["operations_sha256"])

    def test_extra_unapproved_operation_is_rejected(self):
        _, r, before = self.transform()
        r["operations"].append({"kind": "replace_exact", "before": "GWIN01", "after": "GWIN99", "count": 1})
        self.rejected("unknown or reordered", v.apply_exact, before, r["operations"], r["operations_sha256"])

    def test_unknown_operation_kind_is_rejected(self):
        _, r, before = self.transform()
        r["operations"][0]["kind"] = "regex_replace"
        # Exercise the operation-kind guard independently of the manifest seal.
        self.rejected("unknown repair operation", v.apply_exact, before, r["operations"],
                      v.sha256(v.canonical(r["operations"])))

    def test_weighted_second_step_cannot_be_applied_first(self):
        f, r, _ = self.transform(0, 1)
        original = self.git.file(f["original_freeze"], f["path"])
        self.rejected("repair preimage", self.check_transition, f, r, original)

    def test_real_reverse_ancestry_is_false(self):
        f, r, _ = self.transform()
        self.rejected("ancestry false", self.git.ancestor, r["published_commit"], f["original_freeze"])

    def test_wrong_published_parent_is_rejected(self):
        f, r, before = self.transform()
        r["published_parent"] = f["original_freeze"]
        self.rejected("published repair parent differs", self.check_transition, f, r, before)

    def test_wrong_published_commit_is_rejected(self):
        f, r, before = self.transform()
        r["published_commit"] = f["original_freeze"]
        self.rejected("published repair parent differs", self.check_transition, f, r, before)

    def test_wrong_original_commit_metadata_is_rejected(self):
        f = self.m["fixtures"][0]
        wrong = copy.deepcopy(self.m["commits"][f["original_freeze"]])
        wrong["commit_sha256"] = "0" * 64
        self.rejected("commit/tree/parent metadata differs", self.git.commit, f["original_freeze"], wrong)

    def test_wrong_original_tree_is_rejected(self):
        f = self.m["fixtures"][0]
        wrong = copy.deepcopy(self.m["commits"][f["original_freeze"]])
        wrong["tree"] = self.m["commits"][self.m["baseline_commit"]]["tree"]
        self.rejected("commit/tree/parent metadata differs", self.git.commit, f["original_freeze"], wrong)

    def test_extra_historical_repair_is_rejected(self):
        f = self.m["fixtures"][0]
        actual = self.git.path_history(f["original_freeze"], self.m["baseline_commit"], f["path"])
        self.assertEqual(actual, f["expected_path_history"])
        self.rejected("extra/unapproved", v.require_history,
                      actual + [self.m["baseline_commit"]], f["expected_path_history"], f["path"])

    def test_omitting_first_weighted_repair_is_rejected(self):
        f = self.m["fixtures"][0]
        actual = self.git.path_history(f["original_freeze"], self.m["baseline_commit"], f["path"])
        self.rejected("extra/unapproved", v.require_history, actual, actual[1:], f["path"])

    def test_scope_mapping_change_is_rejected(self):
        registry = json.loads(v.read_regular(ARGS.fixture_root, self.m["scope_registry_path"]))
        candidates = json.loads(v.read_regular(ARGS.fixture_root, v.VERIFY + "CANDIDATES.json"))
        contracts = json.loads(v.read_regular(ARGS.fixture_root, v.VERIFY + "CONTRACTS.json"))
        registry["scopes"]["gwin-original"]["roots"][0]["expected"] = "Unexpected.Type"
        self.rejected("frozen candidate mapping drift", v.scope_structure,
                      registry, candidates, contracts, self.m)

    def test_original_freeze_label_change_is_rejected(self):
        registry = json.loads(v.read_regular(ARGS.fixture_root, self.m["scope_registry_path"]))
        candidates = json.loads(v.read_regular(ARGS.fixture_root, v.VERIFY + "CANDIDATES.json"))
        contracts = json.loads(v.read_regular(ARGS.fixture_root, v.VERIFY + "CONTRACTS.json"))
        registry["scopes"]["gwin-original"]["fixtures"][0]["freeze"] = self.m["baseline_commit"]
        self.rejected("original freeze", v.scope_structure, registry, candidates, contracts, self.m)

    def test_path_escape_is_rejected(self):
        for path in ("../manifest.json", "/etc/passwd", "a/../manifest.json", "a//b", "a\\b"):
            with self.subTest(path=path):
                self.rejected("relative path", v.read_regular, v.HERE, path)

    def test_symlink_snapshot_is_rejected(self):
        root = self.temp()
        (root / "manifest.json").symlink_to(v.HERE / "manifest.json")
        self.rejected("symlink not permitted", v.load_manifest, root)

    def test_cli_will_not_overwrite_evidence(self):
        output = self.temp() / "existing.json"
        output.write_bytes(b"preserved\n")
        command = [sys.executable, *(["-O"] if sys.flags.optimize else []), "-B", str(v.HERE / "validate.py"),
                   "--source-repo", str(ARGS.source_repo), "--fixture-root", str(ARGS.fixture_root),
                   "--output", str(output)]
        result = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("refusing to overwrite", result.stderr)
        self.assertEqual(output.read_bytes(), b"preserved\n")

    def test_unchanged_central_driver_still_rejects_original_scope(self):
        # This is the real unchanged function in a separate interpreter. No
        # monkeypatch, injected globals, rewritten source, or exception masking.
        qualifier = Path(ARGS.fixture_root) / self.m["qualifier_path"]
        program = ("import importlib.util,sys\n"
                   "s=importlib.util.spec_from_file_location('actual_original_qualifier',sys.argv[1])\n"
                   "m=importlib.util.module_from_spec(s)\n"
                   "s.loader.exec_module(m)\n"
                   "m.scope('gwin-original')\n")
        command = [sys.executable, *(["-O"] if sys.flags.optimize else []), "-B", "-c", program, str(qualifier)]
        result = subprocess.run(command, env=self.git.env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn('require(git("show", fixture["freeze"]', result.stderr)
        self.assertTrue(result.stderr.rstrip().endswith("ValueError: fixture freeze differs"))
        self.assertEqual(v.sha256(qualifier.read_bytes()), self.m["policy_inputs"][0]["baseline"]["sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-repo", type=Path, default=v.HERE.parents[3])
    parser.add_argument("--fixture-root", type=Path, required=True)
    parser.add_argument("--history-repo", type=Path)
    ARGS, remaining = parser.parse_known_args()
    unittest.main(argv=[sys.argv[0], "-v", *remaining])
