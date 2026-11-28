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
        (self.folder / "commands.log").write_text("lake comparator --config native_three_comparator/displacement.json\n")
        with self.assertRaisesRegex(ValueError, "wrong alternate route"):
            evidence.check_files(self.folder, "alternate", "windows")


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
        source_policy.validate(self.repo, head, self.base, tree or self.tree)

    def test_exact_source_delta(self):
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
