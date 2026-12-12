#!/usr/bin/env python3
"""Source/command-policy controls only: never invokes Lean or package tooling."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import direct4_qualify as driver

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


class Direct4Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.q, cls.old, _ = driver.load_tools(REPO)
        cls.head = cls.q.git(REPO, "rev-parse", "HEAD").decode().strip()
        cls.policy = driver.narrow.read_policy()
        cls.rows = driver.root_rows(cls.policy)
        cls.fixtures, cls.contents = driver.authenticate_fixtures(cls.q, REPO, cls.head)

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="s3-direct4-source-controls-")
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)

    def replay_helper_view(self, payload):
        path = self.directory / driver.REPLAY_HELPER
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(payload)

    def test_exact_historical_replay_helper_remains_supported(self):
        git = driver.narrow.git
        frozen = git(REPO, "show", driver.narrow.BASE + ":" + driver.REPLAY_HELPER)
        self.replay_helper_view(frozen)

        def historical_view(repo, *args):
            self.assertEqual(repo, self.directory)
            return git(REPO, *(arg.replace("HEAD:", driver.narrow.BASE + ":") for arg in args))

        with mock.patch.object(driver.narrow, "git", side_effect=historical_view):
            driver.authenticate_replay_helper(self.directory)

    def test_reviewed_m50_and_m22_replay_helpers(self):
        git = driver.narrow.git
        for revision in (driver.REPLAY_HELPER_REVIEW, driver.M22_REPLAY_REVIEW, driver.INTAKE_REVIEW):
            with self.subTest(revision=revision):
                self.replay_helper_view(git(REPO, "show", revision + ":" + driver.REPLAY_HELPER))

                def reviewed_view(repo, *args):
                    self.assertEqual(repo, self.directory)
                    return git(REPO, *(arg.replace("HEAD", revision) for arg in args))

                with mock.patch.object(driver.narrow, "git", side_effect=reviewed_view):
                    driver.authenticate_replay_helper(self.directory)

    def test_m22_requires_reviewed_ancestry_and_exact_m50_parent(self):
        git = driver.narrow.git
        review = driver.M22_REPLAY_REVIEW
        self.replay_helper_view(git(REPO, "show", review + ":" + driver.REPLAY_HELPER))
        cases = (
            (("merge-base", review, "HEAD"), "lacks its reviewed M22 ancestry"),
            (("show", review + "^:" + driver.REPLAY_HELPER), "outside the reviewed M50 transition"),
            (("merge-base", driver.REPLAY_HELPER_REVIEW, review + "^"), "lacks its reviewed M50 ancestry"),
        )
        for command, message in cases:
            def altered_view(repo, *args):
                self.assertEqual(repo, self.directory)
                if args == ("--no-replace-objects", *command):
                    return b"0" * 40
                return git(REPO, *(arg.replace("HEAD", review) for arg in args))

            with self.subTest(command=command), mock.patch.object(driver.narrow, "git", side_effect=altered_view):
                with self.assertRaisesRegex(ValueError, message):
                    driver.authenticate_replay_helper(self.directory)

    def test_intake_repair_requires_reviewed_ancestry_and_exact_m22_parent(self):
        git = driver.narrow.git
        review = driver.INTAKE_REVIEW
        self.replay_helper_view(git(REPO, "show", review + ":" + driver.REPLAY_HELPER))
        for command, error in (
            (("merge-base", review, "HEAD"), "lacks its reviewed intake ancestry"),
            (("show", review + "^:" + driver.REPLAY_HELPER), "requires its reviewed M22 predecessor"),
            (("merge-base", driver.M22_REPLAY_REVIEW, review + "^"), "lacks its reviewed M22 ancestry"),
        ):
            def altered_view(repo, *args):
                if args == ("--no-replace-objects", *command):
                    return b"0" * 40
                return git(REPO, *(arg.replace("HEAD", review) for arg in args))
            with self.subTest(command=command), mock.patch.object(driver.narrow, "git", side_effect=altered_view):
                with self.assertRaisesRegex(ValueError, error):
                    driver.authenticate_replay_helper(self.directory)

    def test_uncommitted_replay_helper_is_rejected_before_driver_import(self):
        self.replay_helper_view((REPO / driver.REPLAY_HELPER).read_bytes() + b"\n")
        git = driver.narrow.git
        with mock.patch.object(driver.narrow, "git", side_effect=lambda _, *args: git(REPO, *args)):
            with mock.patch.object(driver.narrow, "load_existing_gate") as load:
                with self.assertRaisesRegex(ValueError, "replay helper differs from committed source"):
                    driver.load_tools(self.directory)
                load.assert_not_called()

    def test_arbitrary_committed_replay_helper_is_rejected(self):
        payload = (REPO / driver.REPLAY_HELPER).read_bytes() + b"\n"
        self.replay_helper_view(payload)
        git = driver.narrow.git

        def unreviewed_view(repo, *args):
            self.assertEqual(repo, self.directory)
            if args[-1] == "HEAD:" + driver.REPLAY_HELPER:
                return payload
            return git(REPO, *args)

        with mock.patch.object(driver.narrow, "git", side_effect=unreviewed_view):
            with self.assertRaisesRegex(ValueError, "replay helper is outside the reviewed M50 transition"):
                driver.authenticate_replay_helper(self.directory)

    def small_source_stage(self):
        sources = {
            "Zeta23Arithmetic.New.Filling.FillingTheorem": "import Mathlib\n",
            "Zeta23Arithmetic.New.Endgame.LongForms": "import Zeta23Arithmetic.New.Filling.FillingTheorem\n",
            driver.S3 + "IndependentSupplier": "import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47FrameRank\n",
            "Zeta23Arithmetic.Research.Step4Compression.Continuation.M47FrameRank": "import Mathlib\n",
            driver.S3 + "Terminal": "import " + driver.S3 + "IndependentSupplier\n",
            driver.AUDIT_CORE: "import Lean\n",
        }
        for module, content in sources.items():
            path = self.directory / self.q.module_path(module)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        return self.directory

    def test_exact_four_original_roots_and_literal_fixtures(self):
        self.assertEqual([r["unit_id"] for r in self.rows],
                         ["S3.09", "S3.11::direct-enough", "S3.12::direct-enough", "I333.S3.T::direct-enough"])
        self.assertEqual(self.rows[0]["root"], driver.S3 + "data_rowdim_pos_independent")
        self.assertEqual(self.rows[0]["expected"], "R2S3Expected.RowPositive")
        self.assertIn("RETROSPECTIVE", self.fixtures[0]["provenance"])
        self.assertIn("∀ {P : Parameters} (D : Data P), 0 < D.rowDim", self.contents[driver.ROW_FIXTURE].decode())
        self.assertIn("def Family : Prop", self.contents[driver.COMPLETION_FIXTURE].decode())
        self.assertNotIn("import " + driver.S3, self.contents[driver.COMPLETION_FIXTURE].decode())
        enough = next(p for p in self.policy["per_root"] if p["id"] == "S3.11::direct-enough")
        self.assertIn("Data.m47_actual_positive_row_candidate", enough["expanded_required_reachable_declarations"])
        self.assertNotIn(driver.S3 + "data_rowdim_pos_independent", enough["expanded_required_reachable_declarations"])

    def test_packet_reuses_unchanged_comparator_and_all_five_controls(self):
        sources, rejections = driver.packet_sources(self.q, self.rows, self.contents)
        self.assertEqual(sources[driver.CONSUMER], self.q.probes.consumer(self.rows, self.q.checks).encode())
        existing = self.q.probes.control_sources(self.q.checks)
        self.assertEqual(len(rejections), 5)
        for suffix, (content, diagnostic) in existing.items():
            module = "R3DirectProbe.Control" + suffix
            self.assertEqual(sources[module], content.encode())
            self.assertEqual(rejections[module], diagnostic)
        for row in self.rows:
            self.assertIn(("#print axioms " + row["root"]).encode(), sources[driver.CONSUMER])

    def test_fixtures_precede_all_candidate_modules_and_plan_roundtrips(self):
        sources, _ = driver.packet_sources(self.q, self.rows, self.contents)
        stage = self.small_source_stage()
        plan = driver.build_plan(self.q, stage, sources, self.rows)
        self.assertEqual(json.loads(json.dumps(plan)), plan)
        positions = {module: i for i, (_, _, module) in enumerate(plan["phases"])}
        self.assertLess(max(positions[m] for m in plan["fixture_modules"]),
                        min(positions[m] for m in plan["candidate_modules"]))
        self.assertEqual(len({tag for tag, _, _ in plan["phases"]}), len(plan["phases"]))

    def test_fixture_candidate_import_is_rejected(self):
        sources, _ = driver.packet_sources(self.q, self.rows, self.contents)
        sources[driver.ROW_FIXTURE] += ("\nimport " + driver.S3 + "IndependentSupplier\n").encode()
        with self.assertRaisesRegex(ValueError, "literal fixture imports a candidate module"):
            driver.build_plan(self.q, self.small_source_stage(), sources, self.rows)

    def test_original_dedicated_rh_endpoint_cut_is_preserved(self):
        guard = driver.endpoint_cut_source(self.old)
        self.assertIn("let target := `" + self.old.TERMINAL, guard)
        self.assertIn("OPICANativeTerminalAudit.closure target", guard)
        self.assertIn('let stock := mkConst `RiemannHypothesis', guard)
        self.assertIn('if n != target then', guard)
        self.assertIn('if isRH then throwError "pre-existing unconditional RH used via {n}"', guard)
        self.assertEqual(guard.count("S3_RH_ENDPOINT_CUT_PASS"), 1)

    def test_negative_control_requires_exact_rejection_not_resource_failure(self):
        marker = self.q.checks.TYPE_FAILURE
        self.q.check_command_result(1, "error: " + marker, marker)
        for code in (0, 2, -9, 124):
            with self.subTest(exit=code), self.assertRaises(ValueError):
                self.q.check_command_result(code, "error: " + marker, marker)
        with self.assertRaisesRegex(ValueError, "missing dependency"):
            self.q.check_command_result(1, "unknown module prefix\nerror: " + marker, marker)

    def test_command_verifier_rejects_relabelled_argv(self):
        tag = "packet-R3DirectProbe.ControlExtraHypothesis"
        marker = self.q.checks.TYPE_FAILURE
        log = self.directory / (tag + ".log")
        log.write_text("error: " + marker)
        command = {"argv": ["lake", "env", "lean", "wrong-input.lean"], "cwd": str(self.directory),
                   "log": log.name, "sha256": driver.narrow.sha(log), "rejection_marker": marker,
                   "kernel_rejection": False, "exit_code": 1}
        path = self.directory / (tag + ".command.json")
        path.write_text(json.dumps(command))
        with self.assertRaisesRegex(ValueError, "command argv differs"):
            driver.verify_command(self.q, self.directory, tag, driver.narrow.sha(path),
                                  ["lake", "env", "lean", "intended-control.lean"], marker)

    def test_exporter_population_is_exactly_the_four_original_roots(self):
        source = driver.closure_source(self.q, self.rows, self.directory / "actual-closure.jsonl")
        self.assertEqual(source.count("Step4Closure.exportClosure"), 1)
        for row in self.rows:
            self.assertEqual(source.count("(`" + row["root"] + ", `" + row["module"] + ")"), 1)
        self.assertNotIn("theorem ", source)

    def test_project_dependency_object_changes_are_visible(self):
        module = "Zeta23Arithmetic.Research.Step4Compression.Continuation.M47FrameRank"
        obj = self.directory / ".lake/build/lib/lean" / self.q.module_path(module).with_suffix(".olean")
        obj.parent.mkdir(parents=True)
        obj.write_bytes(b"synthetic object bytes, not a Lean artifact")
        before = driver.project_object_inventory(self.q, self.directory, [module])
        obj.write_bytes(b"changed synthetic object bytes")
        self.assertNotEqual(before, driver.project_object_inventory(self.q, self.directory, [module]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
