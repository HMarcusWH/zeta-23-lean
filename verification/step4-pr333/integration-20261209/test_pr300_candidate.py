"""PR300 source/schema, artifact substitution and nonacceptance controls.

Synthetic records below exercise orchestration only; they are not Lean or Arb
evidence. The source dispatcher and historical Git reads are boundary doubles,
while both compatibility and composite validators execute their real checks.
"""
from contextlib import ExitStack, redirect_stdout
from copy import deepcopy
import io
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_pr300_candidate as check
from research.RHRC.integration.opica_composition.canonical import canonical_bytes, load_bytes


class PR300CandidateControls(unittest.TestCase):
    def setUp(self):
        self.repo = Path(__file__).resolve().parents[3]
        self.head, self.tree = "a" * 40, "b" * 40
        self.run_id, self.attempt = "49192569235", "1"
        self.source = {
            "schema": check.source_check.INTEGRATED_SCHEMA,
            "status": "PASS_SOURCE_SCOPE_ONLY",
            "checked_commit": self.head, "checked_tree": self.tree,
            "path_policy": "c" * 64, "manifest_sha256": "d" * 64,
            "base": "b4e8e58f41fcd8fc9c1df1c9ad6c1a16fc37ffe2",
            "base_tree": "75991d9af7dbf45da720825237cb7e6aec1bc9ac",
            "current_compiler_accepted": False, "full_round4_accepted": False,
            "proof_acceptance": False, "independent_approval": False, "canonical_admission": False,
            "generated_freshness": "SEPARATE_CANONICAL_CHECK_REQUIRED",
            "RH": "OPEN", "C1": "OPEN", "Step4": "OPEN",
        }
        self.history = {
            "parent": check.legacy.FROZEN_HEAD, "parent_tree": check.legacy.FROZEN_TREE,
            "historical_v1_source_policy": check.source_check.original.AUDITED_PATH_POLICY,
            "manifest_sha256": self.source["manifest_sha256"],
            "historical_selector_migration": "PASS_UNCHANGED_ORIGINAL_REQUIREMENTS",
        }
        self.prerequisites = {name: {"result": "success", "outputs": {}}
                              for name in check.REQUIRED_JOBS}
        self.make_groups()

    def make_groups(self):
        self.compatibility = check.source_check.project_inspection(self.source)
        self.compatibility["historical_contract"] = deepcopy(self.history)
        baseline = {
            "schema": "OPICA4_POST299_ACCEPTED_V1_HISTORICAL_RECEIPT_V1",
            "status": "PASS_FROZEN_V1_PREVIOUSLY_ACCEPTED",
            "authority": "REGRESSION_ONLY_NO_CURRENT_HEAD_ACCEPTANCE",
            "run_id": check.legacy.HIST_RUN, "run_attempt": 1,
            "merge": check.legacy.FROZEN_HEAD, "tree": check.legacy.FROZEN_TREE,
            "jobs": sorted(check.legacy.HIST_JOBS), "RH": "OPEN", "Step4": "OPEN",
        }
        self.axioms = "".join(
            "'Zeta23.OPICARound4.ArithmeticFrontier." + name +
            "' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            for name in ("centeredMoment_shift", "oddToEvenMomentShift_range_eq_center_ker",
                         "fixedMomentParityShortExact", "oddToEvenPhysicalMomentShift"))
        direct = {"fresh-refined/" + case + ".json": canonical_bytes({"case": case, "test_fixture": True})
                  for case in check.legacy.CASE_IDS}
        numeric = {
            "schema": "OPICA4_SOURCE_NUMERICS_LANE_V2_CANDIDATE",
            "status": "CANDIDATE_V2_RECOMPUTED_FINITE_SOURCE_NOT_RELEASE",
            "authority": "CANDIDATE_V2_FINITE_INTERVAL_EVIDENCE_NOT_RELEASE",
            "checked_commit": check.legacy.FROZEN_HEAD, "checked_tree": check.legacy.FROZEN_TREE,
            "source_identity": {"head": check.legacy.FROZEN_HEAD,
                                "tree": check.legacy.FROZEN_TREE, "clean": True},
            "modes": ["normal", "optimized"], "case_ids": list(check.legacy.CASE_IDS),
            "independently_recomputed_cases": 6, "contained_interval_comparisons": 10012,
            "direct_case_sha256": {case: check.sha256(direct["fresh-refined/" + case + ".json"])
                                   for case in check.legacy.CASE_IDS},
            "dispositions": {case: {"status": "CERTIFIED_FINITE_POINT_FALSIFICATION_CONTROL",
                                    "scope": "FINITE_POINT_ONLY"} for case in check.legacy.CASE_IDS},
            "acceptance_eligible": False, "kernel_or_cell_authority": False,
            "is_zero_generated_detector": False,
        }
        self.groups = {
            "formal": {
                "historical-v1.json": canonical_bytes(baseline),
                "current-source.json": canonical_bytes(self.source),
                "current-source-compatibility.json": canonical_bytes(self.compatibility),
                "current-parity-axioms.txt": self.axioms.encode(),
            },
            "numeric": {"fresh-result.json": canonical_bytes(numeric), **direct},
            "generated": {
                "post299-source-rhkg.json": canonical_bytes(self.source),
                "rhkg-checked-head.txt": (self.head + "\n").encode(),
                "rhkg-checked-tree.txt": (self.tree + "\n").encode(),
                "rhkg-derived-check.log": b"test fixture only\nRHRC DERIVED STATE: PASS\n",
            },
        }
        self.bindings = {role: check.evidence_binding(role, files, self.source, self.compatibility,
                                                    self.run_id, self.attempt)
                         for role, files in self.groups.items()}

    def authenticated(self, current=None, history=None):
        stack = ExitStack()
        stack.enter_context(patch.object(check.source_check.cli, "validate_descendant",
                                         return_value=self.source if current is None else current))
        stack.enter_context(patch.object(check.source_check, "historical_contract",
                                         return_value=self.history if history is None else history))
        stack.enter_context(patch.object(check.legacy, "current_repo"))
        return stack

    def assemble(self, groups=None, bindings=None, prerequisites=None, run_id=None, attempt=None):
        return check.assemble(self.repo, self.groups if groups is None else groups,
                              self.bindings if bindings is None else bindings,
                              self.run_id if run_id is None else run_id,
                              self.attempt if attempt is None else attempt,
                              self.prerequisites if prerequisites is None else prerequisites)

    def test_integrated_schema_keeps_current_base_and_frozen_history_distinct(self):
        before = deepcopy(self.source)
        with self.authenticated():
            result = self.assemble()
        self.assertEqual(self.source, before)
        self.assertEqual(result["schema"], check.SCHEMA)
        self.assertEqual(result["source_policy_schema"], check.source_check.INTEGRATED_SCHEMA)
        self.assertEqual(result["source_compatibility"]["historical_contract"], self.history)
        self.assertEqual(result["current_head"], self.head)
        self.assertEqual(result["frozen_subject"], check.legacy.FROZEN_HEAD)
        self.assertNotEqual(self.source["base"], result["frozen_subject"])
        for flag in ("merge_ready", "proof_acceptance", "full_round4_accepted",
                     "canonical_admission", "independent_approval"):
            self.assertIs(result[flag], False)
        self.assertEqual(result["independent_release_review"], "PENDING")
        self.assertEqual(result["generated_state_release_check"], "SEPARATE_REQUIRED_GATE")
        self.assertEqual(result["generated_state_check"], "PASS_CURRENT_HEAD_TRANSACTIONAL_DERIVED_STATE")
        self.assertEqual(set(result["evidence_bindings"]), set(check.FILES))

    def test_historical_v3_still_uses_frozen_composite_validator_and_v1_schema(self):
        self.source.update(schema=check.source_check.LEGACY_SCHEMA,
                           base=check.legacy.FROZEN_HEAD, base_tree=check.legacy.FROZEN_TREE,
                           historical_v1_source_policy=check.source_check.original.AUDITED_PATH_POLICY,
                           successor_human_review="PENDING",
                           delta={"added": [], "edited": [], "generated": [], "deleted": []})
        self.make_groups()
        with self.authenticated(), patch.object(check.legacy, "source_check",
                                                wraps=check.legacy.source_check) as original_check:
            result = self.assemble()
        original_check.assert_called_once_with(self.source, self.head, self.tree)
        self.assertEqual(result["schema"], check.LEGACY_COMPOSITE_SCHEMA)
        self.assertIs(result["merge_ready"], False)

    def test_saved_source_must_equal_fresh_clean_checkout_authentication(self):
        for key in ("checked_commit", "checked_tree", "path_policy", "manifest_sha256", "base", "base_tree"):
            fresh = {**self.source, key: "0" * len(self.source[key])}
            with self.subTest(key=key), self.authenticated(current=fresh):
                with self.assertRaisesRegex(ValueError, "fresh current-source"):
                    self.assemble()
        with self.authenticated(), patch.object(check.source_check.cli, "validate_descendant",
                                                side_effect=ValueError("dirty checkout")) as validate:
            with self.assertRaisesRegex(ValueError, "dirty checkout"):
                self.assemble()
            validate.assert_called_once_with(self.repo, require_clean=True)

    def test_json_type_alias_cannot_change_an_authenticated_source_field(self):
        fresh = {**self.source, "scope_count": 1}
        altered = {**fresh, "scope_count": True}
        groups = deepcopy(self.groups)
        groups["formal"]["current-source.json"] = canonical_bytes(altered)
        with self.authenticated(current=fresh):
            with self.assertRaisesRegex(ValueError, "fresh current-source"):
                self.assemble(groups=groups)

    def test_unknown_schema_missing_hold_or_promoted_review_rejected(self):
        for key, value in (("schema", "UNKNOWN_GREEN"), ("proof_acceptance", True),
                           ("independent_approval", True), ("full_round4_accepted", True),
                           ("current_compiler_accepted", True), ("canonical_admission", True),
                           ("successor_human_review", "APPROVED"), ("RH", "PROVED"),
                           ("C1", "PROVED"), ("Step4", "PROVED")):
            current = {**self.source, key: value}
            groups = deepcopy(self.groups)
            groups["formal"]["current-source.json"] = canonical_bytes(current)
            with self.subTest(key=key), self.authenticated(current=current):
                with self.assertRaises(ValueError):
                    self.assemble(groups=groups)
        current = deepcopy(self.source)
        del current["independent_approval"]
        groups = deepcopy(self.groups)
        groups["formal"]["current-source.json"] = canonical_bytes(current)
        with self.authenticated(current=current), self.assertRaises(ValueError):
            self.assemble(groups=groups)

    def test_forged_compatibility_cannot_substitute_history_or_policy(self):
        for key in ("source_inspection_sha256", "path_policy", "historical_contract"):
            forged = deepcopy(self.compatibility)
            forged[key] = {} if key == "historical_contract" else "f" * 64
            groups = deepcopy(self.groups)
            groups["formal"]["current-source-compatibility.json"] = canonical_bytes(forged)
            with self.subTest(key=key), self.authenticated():
                with self.assertRaisesRegex(ValueError, "Saved source compatibility"):
                    self.assemble(groups=groups)
        with self.authenticated(history={**self.history, "manifest_sha256": "f" * 64}):
            with self.assertRaisesRegex(ValueError, "manifest binding"):
                self.assemble()
        with self.authenticated(), patch.object(check.source_check, "historical_contract",
                                                side_effect=ValueError("wrong historical tree")):
            with self.assertRaisesRegex(ValueError, "wrong historical tree"):
                self.assemble()

    def test_all_groups_reject_wrong_run_attempt_source_or_added_authority(self):
        for role in check.FILES:
            mutations = []
            for key, value in (("run_id", "49192569236"), ("attempt", 2), ("attempt", True)):
                bad = deepcopy(self.bindings)
                bad[role]["execution"][key] = value
                mutations.append((key, bad))
            for key in ("checked_commit", "checked_tree", "path_policy", "manifest_sha256"):
                bad = deepcopy(self.bindings)
                bad[role]["source"][key] = "0" * len(bad[role]["source"][key])
                mutations.append((key, bad))
            for key, value in (("proof_acceptance", True), ("successor_human_review", "APPROVED"),
                               ("job_id", "unrelated-job"), ("unexpected", "field")):
                bad = deepcopy(self.bindings)
                bad[role][key] = value
                mutations.append((key, bad))
            for name, bad in mutations:
                with self.subTest(role=role, key=name), self.authenticated():
                    with self.assertRaisesRegex(ValueError, "binding differs"):
                        self.assemble(bindings=bad)
        for run, attempt in (("0", "1"), ("001", "1"), ("1", "0"), ("1", "01"), ("", "1")):
            with self.subTest(run=run, attempt=attempt), self.authenticated():
                with self.assertRaises(ValueError):
                    self.assemble(run_id=run, attempt=attempt)

    def test_missing_group_binding_or_individual_file_is_rejected(self):
        for role in check.FILES:
            bad = deepcopy(self.bindings)
            del bad[role]
            with self.subTest(role=role), self.authenticated(), self.assertRaises(ValueError):
                self.assemble(bindings=bad)
            for filename in check.FILES[role]:
                groups = deepcopy(self.groups)
                del groups[role][filename]
                with self.subTest(file=filename), self.authenticated(), self.assertRaises(ValueError):
                    self.assemble(groups=groups)

    def test_reformatted_evidence_is_not_silently_substituted(self):
        for role, filename in (("formal", "historical-v1.json"), ("numeric", "fresh-result.json"),
                               ("generated", "post299-source-rhkg.json")):
            groups = deepcopy(self.groups)
            groups[role][filename] += b"\n"
            with self.subTest(role=role), self.authenticated():
                with self.assertRaisesRegex(ValueError, "binding differs"):
                    self.assemble(groups=groups)

    def test_generated_receipt_requires_same_source_and_successful_check(self):
        for filename, raw in (("rhkg-checked-head.txt", b"0" * 40 + b"\n"),
                              ("rhkg-checked-tree.txt", b"0" * 40 + b"\n"),
                              ("rhkg-derived-check.log", b"RHRC DERIVED STATE: MATERIALIZED\n"),
                              ("post299-source-rhkg.json", canonical_bytes({**self.source, "path_policy": "f" * 64}))):
            files = {**self.groups["generated"], filename: raw}
            with self.subTest(file=filename), self.assertRaises(ValueError):
                check.evidence_binding("generated", files, self.source, self.compatibility,
                                       self.run_id, self.attempt)

    def test_original_fifteen_jobs_six_cases_and_four_parity_declarations_are_required(self):
        baseline = load_bytes(self.groups["formal"]["historical-v1.json"])
        for key, value in (("jobs", baseline["jobs"][:-1]), ("run_id", check.legacy.HIST_RUN + 1),
                           ("run_attempt", 2), ("run_attempt", True), ("merge", self.head)):
            files = {**self.groups["formal"], "historical-v1.json": canonical_bytes({**baseline, key: value})}
            with self.subTest(history=key), self.assertRaises(ValueError):
                check.evidence_binding("formal", files, self.source, self.compatibility,
                                       self.run_id, self.attempt)
        numeric = load_bytes(self.groups["numeric"]["fresh-result.json"])
        for key, value in (("case_ids", numeric["case_ids"][:-1]), ("modes", ["normal"]),
                           ("checked_commit", self.head), ("contained_interval_comparisons", 0),
                           ("acceptance_eligible", True)):
            files = {**self.groups["numeric"], "fresh-result.json": canonical_bytes({**numeric, key: value})}
            with self.subTest(numeric=key), self.assertRaises(ValueError):
                check.evidence_binding("numeric", files, self.source, self.compatibility,
                                       self.run_id, self.attempt)
        files = deepcopy(self.groups["numeric"])
        files["fresh-refined/" + check.legacy.CASE_IDS[0] + ".json"] += b"\n"
        with self.assertRaisesRegex(ValueError, "case bytes differ"):
            check.evidence_binding("numeric", files, self.source, self.compatibility,
                                   self.run_id, self.attempt)
        for text in (self.axioms.replace("fixedMomentParityShortExact", "unrelatedTheorem"),
                     self.axioms.replace("Quot.sound", "custom_axiom"),
                     self.axioms.splitlines(keepends=True)[0] * 4):
            files = {**self.groups["formal"], "current-parity-axioms.txt": text.encode()}
            with self.assertRaises(ValueError):
                check.evidence_binding("formal", files, self.source, self.compatibility,
                                       self.run_id, self.attempt)

    def test_failed_skipped_cancelled_or_missing_prerequisite_rejected(self):
        for name in check.REQUIRED_JOBS:
            for status in ("failure", "skipped", "cancelled", "pending", None):
                jobs = deepcopy(self.prerequisites)
                jobs[name]["result"] = status
                with self.subTest(job=name, status=status), self.assertRaises(ValueError):
                    self.assemble(prerequisites=jobs)
            jobs = deepcopy(self.prerequisites)
            del jobs[name]
            with self.assertRaises(ValueError):
                self.assemble(prerequisites=jobs)

    def test_binding_and_aggregate_cli_preserve_exact_uploaded_file_layout(self):
        with TemporaryDirectory() as temporary, self.authenticated(), redirect_stdout(io.StringIO()):
            root = Path(temporary)
            for role, files in self.groups.items():
                for name, raw in files.items():
                    path = root / role / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(raw)
                argv = ["check_pr300_candidate.py", "bind", "--repo", str(self.repo),
                        "--role", role, "--directory", str(root / role),
                        "--run-id", self.run_id, "--attempt", self.attempt,
                        "--output", str(root / role / (role + "-binding.json"))]
                with patch.object(sys, "argv", argv):
                    check.main()
                self.assertEqual(load_bytes((root / role / (role + "-binding.json")).read_bytes()),
                                 self.bindings[role])
            output = root / "aggregate.json"
            argv = ["check_pr300_candidate.py", "assemble", "--repo", str(self.repo),
                    "--formal", str(root / "formal"), "--numeric", str(root / "numeric"),
                    "--generated", str(root / "generated"),
                    "--run-id", self.run_id, "--attempt", self.attempt,
                    "--prerequisites", canonical_bytes(self.prerequisites).decode(),
                    "--output", str(output)]
            with patch.object(sys, "argv", argv):
                check.main()
            self.assertEqual(load_bytes(output.read_bytes())["schema"], check.SCHEMA)
            with patch.object(sys, "argv", argv), self.assertRaisesRegex(ValueError, "replace an existing"):
                check.main()

    def test_receipt_paths_reject_links_source_tree_and_duplicate_json_fields(self):
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            original = root / "input.json"
            original.write_bytes(b'{"schema":"first","schema":"second"}')
            alias = root / "alias.json"
            alias.symlink_to(original)
            with self.assertRaises(ValueError):
                check.read_evidence(self.repo, alias)
            with self.assertRaises(ValueError):
                check.read_evidence(self.repo, self.repo / "README.md")
            with self.assertRaisesRegex(ValueError, "duplicate JSON"):
                load_bytes(check.read_evidence(self.repo, original))


if __name__ == "__main__":
    unittest.main()
