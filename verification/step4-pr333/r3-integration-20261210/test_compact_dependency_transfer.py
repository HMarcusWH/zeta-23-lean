#!/usr/bin/env python3
"""Exercise compact source and dependency receipt validators without Lean."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import compact_dependency_rebuild as dependencies
from supplemental import load


class DependencyTransferTest(unittest.TestCase):
    def test_committed_support_manifest_applies_exact_repairs(self):
        repo = dependencies.REPO
        directory = repo / "verification/step4-pr333/r3-successor-source"
        manifest = directory / "REPAIRS.json"
        repairs = load("compact_support_stage_repairs", directory / "apply_compact_sources.py")
        rows = [row for row in json.loads(manifest.read_bytes())["compact_changes"]
                if row["path"] in repairs.PATHS]
        self.assertEqual(len(rows), 2)
        from s3_direct import identity

        with tempfile.TemporaryDirectory() as work:
            stage = Path(work).resolve() / "stage"
            for row in rows:
                path = stage / row["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(repairs.git(repo, "cat-file", "blob", row["preimage_git_blob"]))
            (stage / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            receipt = stage.parent / "s3-source.json"
            sources = repairs.tracked_inventory(stage)
            receipt.write_bytes(json.dumps({**identity(), "sources": sources}).encode())
            original_receipt = receipt.read_bytes()
            read_bytes = Path.read_bytes

            def modified_manifest(path):
                data = read_bytes(path)
                return data + b"\n" if path == manifest else data

            with patch.object(Path, "read_bytes", modified_manifest):
                with self.assertRaisesRegex(ValueError, "reviewed compact support-repair manifest differs"):
                    repairs.apply(repo, stage, receipt, manifest)
            self.assertEqual(receipt.read_bytes(), original_receipt)
            self.assertEqual(repairs.tracked_inventory(stage), sources)

            repairs.apply(repo, stage, receipt, manifest)
            effective = json.loads(receipt.read_bytes())
            # Exercise the same whole-record comparison as stock, closure and source joins.
            self.assertEqual(effective, {**identity(), "sources": repairs.tracked_inventory(stage)})
            stage_repairs = json.loads(receipt.with_name("s3-source-r3-support-repairs.json").read_bytes())
            self.assertEqual(stage_repairs["schema"], "PR333_R3_COMPACT_SUPPORT_REPAIRS_V2")
            self.assertIs(stage_repairs["proof_acceptance"], False)
            self.assertEqual(stage_repairs["manifest_sha256"], repairs.digest(manifest.read_bytes()))
            self.assertEqual(receipt.with_name(stage_repairs["predecessor_receipt"]).read_bytes(), original_receipt)
            self.assertEqual(stage_repairs["predecessor_receipt_sha256"], repairs.digest(original_receipt))
            self.assertEqual(stage_repairs["effective_receipt"], receipt.name)
            self.assertEqual(stage_repairs["effective_receipt_sha256"], repairs.digest(receipt.read_bytes()))
            for row, binding in zip(rows, stage_repairs["paths"], strict=True):
                self.assertEqual(repairs.blob((stage / row["path"]).read_bytes()), row["postimage_git_blob"])
                self.assertEqual(binding, {"path": row["path"], "before_blob": row["preimage_git_blob"],
                    "after_blob": row["postimage_git_blob"], "before_sha256": sources[row["path"]],
                    "after_sha256": effective["sources"][row["path"]]})

    def test_receipt_requires_same_clean_rebuild_and_runtime_members(self):
        gate = dependencies.gate
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            head = "1" * 40
            tree = "2" * 40
            identity = {"head": head, "tree": tree}
            pins = {"mathlib": "3" * 40}
            archive = "4" * 64
            compiler = "5" * 64
            runtime = {"receipt_sha256": "6" * 64, "members_sha256": "7" * 64}
            before = output / "dependency-before-build.json"
            gate.save(before, {**identity, "preexisting_objects": 0,
                               "packages": [{"name": "mathlib", "commit": pins["mathlib"]}]})
            log = output / "dependency-build.log"
            log.write_bytes(b"transfer verifier regression fixture\n")
            command = output / "dependency-build.command.json"
            gate.save(command, {"argv": dependencies.BUILD, "exit_code": 0, "log": log.name,
                                "sha256": gate.sha(log)})
            build = output / dependencies.NAME
            gate.save(build, {**identity, "schema": "PR333_COMPACT_CLEAN_DEPENDENCY_REBUILD_V1",
                "proof_acceptance": False, "clean_input_sha256": gate.sha(before),
                "build_command_sha256": gate.sha(command), "compiler_sha256": compiler,
                "runtime_members_sha256": runtime["members_sha256"], "source_pins": pins,
                "objects": {"mathlib/.lake/build/lib/lean/Mathlib.olean": "8" * 64}})
            transfer = output / dependencies.TRANSFER
            gate.save(transfer, {**identity, "schema": "PR333_COMPACT_DEPENDENCY_TRANSFER_V1",
                "proof_acceptance": False, "build_evidence_sha256": gate.sha(build),
                "archive_sha256": archive, "archive_bytes": 1})
            use = output / "compact-dependency-reuse.json"
            gate.save(use, {**identity, "schema": "PR333_COMPACT_DEPENDENCY_REUSE_V1",
                "proof_acceptance": False, "transfer_sha256": gate.sha(transfer), "archive_sha256": archive,
                "source_pins": pins, "compiler_sha256": compiler, "object_count": 1,
                "runtime_receipt_sha256": runtime["receipt_sha256"],
                "runtime_members_sha256": runtime["members_sha256"]})
            self.assertEqual(dependencies.verify_reuse(head, tree, output, runtime)["source_pins"], pins)
            with self.assertRaisesRegex(ValueError, "runtime members differ"):
                dependencies.verify_reuse(head, tree, output, {**runtime, "members_sha256": "0" * 64})
            with log.open("ab") as stream:
                stream.write(b"tampered log")
            with self.assertRaisesRegex(ValueError, "rebuild did not finish"):
                dependencies.verify_reuse(head, tree, output, runtime)


if __name__ == "__main__":
    unittest.main()
