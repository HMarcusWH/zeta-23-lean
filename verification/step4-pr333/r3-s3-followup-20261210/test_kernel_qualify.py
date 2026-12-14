#!/usr/bin/env python3
"""Synthetic Python guard tests; no Lean, checker, sandbox, or proof receipts."""
from __future__ import annotations

import gzip
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

import kernel_qualify as k

REPO = Path(os.environ.get("S3_KERNEL_TEST_REPO", str(Path(__file__).resolve().parents[3])))
k.require(k.sha(REPO / k.Q_REL) == k.Q_SHA, "tests require the unchanged real R2 helper")
q = k.load("s3_kernel_test_original_q", REPO / k.Q_REL)


class KernelAdapterControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="s3-kernel-python-controls-")
        self.root = Path(self.temp.name)
        self.args = SimpleNamespace(repo=REPO, head="a" * 40, scope="s3-original-direct4",
                                    stage=self.root / "stage", evidence=self.root / "proof", out=self.root / "adapter")
        self.args.stage.mkdir()
        self.args.evidence.mkdir()
        self.args.out.mkdir()
        self.rows = [{"root": "Synthetic.Candidate.actual", "module": "Synthetic.Candidate",
                      "fixture_module": "Synthetic.Expected", "expected": "Synthetic.Expected.Statement"}]
        self.binding = {"roots": self.rows, "consumer": "Synthetic.Consumer"}

    def tearDown(self):
        self.temp.cleanup()

    def command(self, tag, argv, text="", code=0, kernel_reject=False):
        log = self.args.out / (tag + ".log")
        log.write_text(text)
        record = {"argv": [str(x) for x in argv], "cwd": str(self.args.stage), "exit_code": code,
                  "log": log.name, "sha256": k.sha(log), "rejection_marker": None,
                  "kernel_rejection": kernel_reject}
        path = self.args.out / (tag + ".command.json")
        k.save(path, record)
        return path, k.sha(path)

    def test_only_two_fixed_scope_interfaces(self):
        self.assertEqual(set(k.SCOPES), {"s3-original-direct4", "s3-actual-physical7"})
        self.assertEqual([x["count"] for x in k.SCOPES.values()], [4, 7])
        self.assertNotIn("s3-kernel-rank", k.SCOPES)

    def test_alternate_keeps_all_aliases_and_unchanged_primitive_population(self):
        rows = [dict(self.rows[0], root=f"Synthetic.Candidate.actual{i}") for i in range(4)]
        plan = k.alternate_plan(q, self.args, dict(self.binding, roots=rows))
        self.assertEqual(len(plan), 9)
        self.assertEqual(plan["alternate-preflight"][1], REPO / k.PREFLIGHT_REL)
        for module in k.MODULES:
            argv = plan[module + "-export"]
            tail = argv[argv.index("--") + 1:]
            self.assertEqual(tail, [f"r2_check_{i}" for i in range(4)] + q.PRIMITIVES)
            self.assertIn("set -C", argv[4])
        self.assertIn("--solution-from-export=" + str(self.args.out / "raw/R2AlternateInvalid.ndjson"),
                      plan["invalid-export-rejection"])

    def test_wrappers_reuse_exact_root_and_external_invalid_control(self):
        valid = k.wrapper_source(q, self.rows, "R2AlternateSolution").decode()
        invalid = k.wrapper_source(q, self.rows, "R2AlternateInvalid").decode()
        self.assertIn("import Synthetic.Candidate\n", valid)
        self.assertIn(": Synthetic.Expected.Statement := @Synthetic.Candidate.actual", valid)
        self.assertNotIn("import Synthetic.Candidate", invalid)
        self.assertIn(": Synthetic.Expected.Statement := by sorry", invalid)
        with self.assertRaisesRegex(ValueError, "unexpected alternate module"):
            k.wrapper_source(q, self.rows, "UnregisteredSolution")

    def test_exact_command_acceptance_and_changed_argv_rejection(self):
        argv = ["lake", "env", "leanchecker", "--fresh", "Synthetic.Consumer"]
        path, digest = self.command("fresh", argv)
        k.verify_command(q, self.args, "fresh", digest, argv)
        changed = k.read(path)
        changed["argv"].remove("--fresh")
        path.write_bytes(k.encoded(changed))
        with self.assertRaisesRegex(ValueError, "argv/cwd/rejection policy"):
            k.verify_command(q, self.args, "fresh", k.sha(path), argv)

    def test_changed_log_rejected_even_when_command_receipt_unchanged(self):
        argv = ["lake", "comparator"]
        _, digest = self.command("check", argv, "original\n")
        (self.args.out / "check.log").write_text("replacement\n")
        with self.assertRaisesRegex(ValueError, "command log changed"):
            k.verify_command(q, self.args, "check", digest, argv)

    def test_changed_cwd_rejected(self):
        argv = ["lake", "comparator"]
        path, _ = self.command("check", argv)
        record = k.read(path)
        record["cwd"] = str(self.root / "foreign-stage")
        path.write_bytes(k.encoded(record))
        with self.assertRaisesRegex(ValueError, "argv/cwd/rejection policy"):
            k.verify_command(q, self.args, "check", k.sha(path), argv)

    def test_negative_requires_real_axiom_diagnostic_and_exact_status(self):
        argv = ["lake", "comparator"]
        for i, (code, log) in enumerate([(-9, "sorryAx axiom"), (1, "unrelated parser error"),
                                        (0, "sorryAx axiom"), (1, "sorryAx axiom\nYour solution is okay!")]):
            tag = "bad" + str(i)
            _, digest = self.command(tag, argv, log, code, True)
            with self.assertRaisesRegex(ValueError, "forbidden-axiom rejection"):
                k.verify_command(q, self.args, tag, digest, argv, kernel_reject=True)
        _, digest = self.command("intended", argv, "forbidden axiom sorryAx\n", 1, True)
        k.verify_command(q, self.args, "intended", digest, argv, kernel_reject=True)

    def test_negative_receipt_cannot_change_rejection_policy(self):
        argv = ["lake", "comparator"]
        path, _ = self.command("control", argv, "sorryAx axiom", 1, False)
        with self.assertRaisesRegex(ValueError, "argv/cwd/rejection policy"):
            k.verify_command(q, self.args, "control", k.sha(path), argv, kernel_reject=True)

    def test_fresh_must_name_exact_consumer_once(self):
        good = "replaying Synthetic.Consumer with --fresh\n"
        k.check_fresh_log(good, self.binding)
        for text in ("", "replaying Smoke with --fresh\n", good + good):
            with self.assertRaisesRegex(ValueError, "target replay marker"):
                k.check_fresh_log(text, self.binding)

    def test_exact_configs_reject_disabled_checker_or_added_axiom(self):
        for name, invalid in (("comparator.json", False), ("comparator-invalid.json", True)):
            k.save(self.args.out / name, q.alternate_config(self.rows, invalid=invalid))
        k.verify_configs(q, self.args.out, self.rows)
        path = self.args.out / "comparator.json"
        original = q.alternate_config(self.rows)
        changes = [dict(original, enable_nanoda=False), dict(original, theorem_names=[]),
                   dict(original, permitted_axioms=original["permitted_axioms"] + ["sorryAx"]),
                   dict(original, skip_preflight=True)]
        for changed in changes:
            path.write_bytes(k.encoded(changed))
            with self.assertRaisesRegex(ValueError, "exact alternate config differs"):
                k.verify_configs(q, self.args.out, self.rows)

    def test_raw_export_archive_preserves_bytes_and_detects_changes(self):
        raw, archive = self.root / "synthetic.ndjson", self.root / "synthetic.ndjson.gz"
        raw.write_bytes(b'{"synthetic_control_only":true}\n')
        before = k.archive_export(raw, archive)
        self.assertEqual(before, k.archive_identity(archive))
        self.assertEqual(before["raw"]["sha256"], k.sha(raw))
        with gzip.open(archive, "wb") as stream:
            stream.write(b"different synthetic control\n")
        self.assertNotEqual(before, k.archive_identity(archive))
        archive.write_bytes(b"not gzip")
        with self.assertRaises((OSError, EOFError)):
            k.archive_identity(archive)

    def test_empty_export_rejected(self):
        raw = self.root / "empty"
        raw.write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "empty or absent proof export"):
            k.archive_export(raw, self.root / "empty.gz")

    def test_duplicate_json_and_symlink_evidence_rejected(self):
        path = self.root / "duplicate.json"
        path.write_text('{"scope":"first","scope":"second"}')
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            k.read(path)
        (self.args.out / "link").symlink_to(path)
        with self.assertRaisesRegex(ValueError, "unexpected evidence symlink"):
            k.files(self.args.out)

    def test_external_draft_cannot_mint_execution_receipt(self):
        if Path(k.__file__).resolve() == (REPO / k.ADAPTER_REL).resolve():
            self.skipTest("installed adapter is executable after commit authentication")
        with self.assertRaisesRegex(ValueError, "install and commit"):
            k.route_context(self.args)

    def test_default_and_nanoda_markers_both_required(self):
        markers = ("Running nanoda kernel on solution", "nanoda kernel accepts the solution",
                   "Running Lean default kernel on solution", "Lean default kernel accepts the solution",
                   "Your solution is okay!")
        q.check_markers("\n".join(markers))
        for missing in range(len(markers)):
            with self.assertRaises(ValueError):
                q.check_markers("\n".join(x for i, x in enumerate(markers) if i != missing))


if __name__ == "__main__":
    unittest.main()
