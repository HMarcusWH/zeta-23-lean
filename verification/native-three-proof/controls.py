"""Rejection controls for graph, statement, and comparator evidence."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import evidence
import source_policy


class ReceiptControls(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.folder = Path(scratch.name)
        self.audit = self.folder / "audit"
        self.audit.mkdir()
        patcher = patch.object(evidence, "SHARED_ROOTS", set())
        self.addCleanup(patcher.stop)
        patcher.start()
        spec = evidence.route_spec("windows")
        self.root = spec["terminal"]
        self.module = spec["module"]
        supplier = evidence.read(evidence.HERE / "ROUTES.json")["shared_literal_supplier"]
        refs = sorted([spec["consumer"], supplier])
        self.record = {
            "schema": "NATIVE_THREE_PROOF_AUDIT_V1", "root": self.root,
            "module": self.module, "type": "RiemannHypothesis", "type_expr": "fixture",
            "exact_rh": True, "axioms": ["propext"], "count": 3,
            "complete_structural_edges": True, "direct": refs, "required": refs, "forbidden": [],
        }
        fixture_contract = {self.root: {"module": self.module, "exact_rh": True,
            "required": refs, "direct": refs, "forbidden": []}}
        patcher = patch.object(evidence, "root_contracts", return_value=fixture_contract)
        self.addCleanup(patcher.stop)
        patcher.start()
        self.terminal = {"name": self.root, "module": self.module, "type_refs": [],
                         "value_refs": refs, "structural_refs": [refs[0], refs[0]]}
        self.rows = sorted([self.terminal, *[
            {"name": name, "module": "Fixture.Source", "type_refs": [], "value_refs": [],
             "structural_refs": []} for name in refs]], key=lambda row: row["name"])

    def check(self):
        evidence.write(self.audit / f"{self.root}.json", self.record)
        (self.audit / f"{self.root}.edges.jsonl").write_text(
            "".join(json.dumps(row) + "\n" for row in self.rows))
        evidence.check_audit(self.folder, "windows")

    def test_valid_repeated_structural_edges(self):
        self.check()

    def test_hidden_terminal_premise(self):
        self.record["type"] = "P → RiemannHypothesis"
        with self.assertRaisesRegex(ValueError, "terminal type"):
            self.check()

    def test_unallowed_axiom(self):
        self.record["axioms"] = ["sorryAx"]
        with self.assertRaisesRegex(ValueError, "invalid theorem audit"):
            self.check()

    def test_wrong_root_origin(self):
        self.record["module"] = "Other"
        with self.assertRaisesRegex(ValueError, "origin"):
            self.check()

    def test_missing_value_edge(self):
        self.terminal["value_refs"] = []
        with self.assertRaisesRegex(ValueError, "route dependencies"):
            self.check()

    def test_producer_cannot_weaken_required_policy(self):
        self.record["required"] = []
        with self.assertRaisesRegex(ValueError, "independent root dependency policy"):
            self.check()

    def test_duplicate_json_keys_refused(self):
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            json.loads('{"name":"one","name":"two"}', object_pairs_hook=evidence.unique_fields)

    def test_same_count_missing_structural_dependency(self):
        self.terminal["structural_refs"] = ["Missing.dependency"]
        with self.assertRaisesRegex(ValueError, "missing dependency"):
            self.check()

    def test_wrong_row_order(self):
        self.rows.reverse()
        with self.assertRaisesRegex(ValueError, "unsorted"):
            self.check()

    def test_unsafe_overlay_path(self):
        for value in ("../../outside.lean", "/absolute.lean", "./extra.lean", "a//b"):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "unsafe"):
                source_policy.safe_path(value)

    def test_wrong_alternate_route(self):
        (self.folder / "checker").mkdir()
        (self.folder / "checker" / "checker-preflight-pass.txt").write_text("NATIVE_CHECKER_PREFLIGHT_PASS")
        (self.folder / "command-status.log").write_text("0\n")
        (self.folder / "lean-version.log").write_text("Lean (version 4.35.0, x86_64)")
        for phase in ("before", "after"):
            (self.folder / f"pins-{phase}.log").write_text("NATIVE_COMMON_PIN_PASS Lean (version 4.35.0, x86_64)")
        (self.folder / "commands.log").write_text("lake comparator --config native_three_comparator/displacement.json\n")
        with self.assertRaisesRegex(ValueError, "wrong alternate route"):
            evidence.check_files(self.folder, "alternate", "windows")

    def test_actual_terminal_comparator_sequence(self):
        markers = ["Running nanoda kernel on solution", "nanoda kernel accepts the solution",
                   "Running Lean default kernel on solution", "Lean default kernel accepts the solution",
                   "Your solution is okay!", "Exit status: 0"]
        for route, solution, theorem in (
            ("windows", "NativeWindowsSolution", "compact_windows_rh"),
            ("displacement", "NativeDisplacementSolution", "compact_displacement_rh"),
        ):
            export = f"Exporting #[Quot, {theorem}, propext] from {solution}"
            lines = [export, *markers]
            evidence.check_terminal_comparator("\n".join(lines), route)
            for index in range(len(lines)):
                with self.subTest(route=route, missing=index), self.assertRaises(ValueError):
                    evidence.check_terminal_comparator("\n".join(lines[:index]+lines[index+1:]), route)
            for bad in (list(reversed(lines)), lines+[markers[-2]], lines+["nanoda kernel rejected the solution"],
                        lines+["Exit status: 1"], [*lines[:1], *markers[2:4], *markers[:2], *markers[4:]]):
                with self.assertRaises(ValueError):
                    evidence.check_terminal_comparator("\n".join(bad), route)
            with self.assertRaises(ValueError):
                evidence.check_terminal_comparator("\n".join(lines),
                    "displacement" if route == "windows" else "windows")


class SourceControls(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.repo = Path(scratch.name)
        self.git("init", "-q")
        self.git("config", "core.autocrlf", "false")
        policy = self.repo / source_policy.PARENT_POLICY
        policy.parent.mkdir(parents=True)
        policy.write_bytes(b'{"example":"compact policy"}\n')
        self.active = "research/RHRC/graph/generated/fixture.json"
        self.frozen = sorted(source_policy.FROZEN_PRODUCTS)[0]
        manifest = self.repo / source_policy.GENERATED_MANIFEST
        manifest.parent.mkdir(parents=True)
        generated = [self.active, *sorted(source_policy.FROZEN_PRODUCTS), *[
            f"research/RHRC/graph/generated/fixture-{index}.json" for index in range(76)]]
        evidence.write(manifest, {"generated": [{"path": name} for name in generated]})
        for name in (self.active, self.frozen):
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("{}\n")
        self.file = self.repo / "Zeta23" / "Overlay.lean"
        self.file.parent.mkdir()
        before, after = b"def number := 1\n", b"def number := 2\n"
        self.file.write_bytes(before)
        self.commit("compact")
        self.base, self.tree = self.git("rev-parse", "HEAD", "HEAD^{tree}").splitlines()
        self.file.write_bytes(after)
        self.lock = self.repo / source_policy.LOCK
        self.lock.parent.mkdir(parents=True)
        self.policy = {
            "schema": "NATIVE_THREE_PROOF_SOURCE_LOCK_V1", "base": self.base,
            "base_tree": self.tree, "compact_policy_sha256": source_policy.sha(policy.read_bytes()),
            "delta": [{"path": "Zeta23/Overlay.lean", "status": "M",
                       "sha256": source_policy.sha(after), "preimage": source_policy.sha(before),
                       "git_blob": self.git("hash-object", str(self.file)).strip()}],
        }
        evidence.write(self.lock, self.policy)
        self.commit("candidate")

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-C", str(self.repo), "-c", "user.name=Fixture",
             "-c", "user.email=fixture@example.invalid", *args], text=True)

    def commit(self, message):
        self.git("add", "--all")
        self.git("commit", "-qm", message)

    def check(self, tree=None):
        head = self.git("rev-parse", "HEAD").strip()
        return source_policy.validate(self.repo, head, self.base, tree or self.tree)

    def test_integrated_marker_cannot_downgrade_to_historical_policy(self):
        marker = self.repo / "research/RHRC/integration/documentation_combined/MERGE_ALL_SCOPE.json"
        marker.parent.mkdir(parents=True, exist_ok=True)
        marker.write_text("{}")
        head = self.git("rev-parse", "HEAD").strip()
        with self.assertRaisesRegex(ValueError, "Integrated anchor unavailable"):
            source_policy.integrated_source(self.repo, head)

    def test_exact_source_delta(self):
        self.check()

    def test_only_published_active_product_changes_are_accepted(self):
        (self.repo / self.active).write_text('{"generated": true}\n')
        self.commit("published canonical candidate")
        result = self.check()
        self.assertEqual(result["generated"], [self.active])
        self.assertNotIn(self.active, result["authored_paths"])

    def test_frozen_modification_is_refused(self):
        (self.repo / self.frozen).write_text('{"replaced": true}\n')
        self.commit("replace a frozen result")
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            self.check()

    def test_active_product_removal_is_refused(self):
        (self.repo / self.active).unlink()
        self.commit("remove a generated result")
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            self.check()

    def test_wrong_source_tree(self):
        with self.assertRaisesRegex(ValueError, "source tree differs"):
            self.check(tree="0" * 40)

    def test_stale_preimage(self):
        self.policy["delta"][0]["preimage"] = "0" * 64
        evidence.write(self.lock, self.policy)
        self.commit("stale preimage")
        with self.assertRaisesRegex(ValueError, "preimage differs"):
            self.check()

    def test_injected_untracked_or_tracked_source(self):
        path = self.file.with_name("Injected.lean")
        path.write_text("def unexpected := 0\n")
        with self.assertRaisesRegex(ValueError, "dirty"):
            self.check()
        self.commit("unreviewed path")
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            self.check()


if __name__ == "__main__":
    unittest.main()
