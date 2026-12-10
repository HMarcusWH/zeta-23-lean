#!/usr/bin/env python3
"""Exercise the shared dependency receipt validator with source-only controls."""

from pathlib import Path
import tempfile
import unittest

import compact_dependency_rebuild as dependencies


class DependencyTransferTest(unittest.TestCase):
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
