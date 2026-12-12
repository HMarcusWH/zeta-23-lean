"""Regression controls for ordinary transfers, preflight diagnostics and batch reads."""
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import compact_preflight as probes
import retained_stage as t
from s3_direct import HERE, REPO, diagnostic, git, read_blob


class Controls(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.temp = Path(work.name)
        self.build = self.temp / "build"
        self.key = "lib/lean/" + t.ROOT.replace(".", "/") + ".olean"
        obj = self.build / self.key
        obj.parent.mkdir(parents=True)
        obj.write_bytes(b"fixture")
        self.allowed = {self.key}
        self.files = t.inventory(self.build, self.allowed)

    def test_roundtrip(self):
        t.pack(self.build, self.temp, self.files)
        dest = self.temp / "warm"
        t.unpack(dest, self.temp / t.ARCHIVE, self.files, self.allowed)
        self.assertEqual(self.files, t.inventory(dest, self.allowed))
        with self.assertRaisesRegex(ValueError, "empty destination"):
            t.unpack(dest, self.temp / t.ARCHIVE, self.files, self.allowed)

    def test_drift_fails_closed(self):
        t.pack(self.build, self.temp, self.files)
        dest = self.temp / "warm"
        for drift in ("size", "hash", "research"):
            bad = copy.deepcopy(self.files)
            if drift == "size":
                bad[self.key][0] += 1
            elif drift == "hash":
                bad[self.key][1] = "d" * 64
            else:
                bad["lib/lean/Zeta23Arithmetic/Research/Step4Compression/S3/Terminal.olean"] = bad[self.key]
            with self.subTest(drift=drift), self.assertRaises(ValueError):
                t.unpack(dest, self.temp / t.ARCHIVE, bad, self.allowed)
            self.assertFalse(dest.exists())

    def test_no_inherited_extras_or_links(self):
        extra = self.build / "unexpected.olean"
        extra.write_bytes(b"stale")
        with self.assertRaisesRegex(ValueError, "unexpected"):
            t.inventory(self.build, self.allowed)
        extra.unlink()
        extra.symlink_to(self.build / self.key)
        with self.assertRaisesRegex(ValueError, "linked"):
            t.inventory(self.build, self.allowed)

    def test_independent_lanes_cannot_reuse(self):
        with patch.dict(os.environ, {"STEP4_RETAINED_DIR": str(self.temp)}):
            for name in ("family003", "weighted", "native-prefix", "independent-repeat", "alternate"):
                with self.assertRaisesRegex(ValueError, "isolated"):
                    t.restore(self.build, self.temp, "paper", name)

    def test_manifest_and_toolchain_skew(self):
        t.save(self.temp / t.MANIFEST, {"inputs": {"platform": "other"}})
        with patch.dict(os.environ, {"STEP4_RETAINED_DIR": str(self.temp), "STEP4_RETAINED_MANIFEST": "d" * 64}):
            with self.assertRaisesRegex(ValueError, "manifest differs"):
                t.restore(self.build, self.temp, "paper", "long")
            os.environ["STEP4_RETAINED_MANIFEST"] = t.sha256(self.temp / t.MANIFEST)
            with patch.object(t, "fingerprint", return_value={"platform": "this"}):
                with self.assertRaisesRegex(ValueError, "inputs differ"):
                    t.restore(self.build, self.temp, "paper", "long")

    def test_retained_cone_excludes_research(self):
        paths = t.retained_sources(REPO)
        self.assertIn("Zeta23Arithmetic/New/Rows/ComparisonForms", paths)
        self.assertFalse(any("/Research/" in path for path in paths))

    def test_repair_ledger_source_pairs(self):
        ledger = json.loads((HERE / "r3-research-intake-20261212/CI_REPAIRS.json").read_bytes())
        self.assertEqual({row["path"] for row in ledger["sources"]},
                         {m.replace(".", "/") + ".lean" for m in probes.ERRORS})
        for row in ledger["sources"]:
            old = git("show", ledger["diagnostic_head"] + ":" + row["path"])
            self.assertEqual(hashlib.sha256(old).hexdigest(), row["preimage_sha256"])
            self.assertEqual(t.sha256(REPO / row["path"]), row["postimage_sha256"])

    def test_diagnostic_keeps_first_error_and_tail(self):
        log = "warning\n" * 4000 + "RowCaps.lean:474: error: failed to synthesize\n" + "more\n" * 8000 + "end"
        excerpt = diagnostic(log)
        self.assertIn("RowCaps.lean:474:", excerpt)
        self.assertTrue(excerpt.endswith("end"))
        self.assertLessEqual(len(excerpt), 12000)

    def test_batch_odd_path_and_corruption(self):
        root = self.temp / "repository"
        subprocess.run(["git", "init", "-q", root], check=True)
        source = root / "space\tδ\n.lean"
        data = b"abc"
        source.write_bytes(data)
        oid = subprocess.check_output(["git", "-C", root, "hash-object", "-w", source]).strip()
        good = subprocess.check_output(["git", "-C", root, "cat-file", "--batch"], input=oid + b"\n")
        self.assertEqual(read_blob(io.BytesIO(good), oid), data)
        for bad in (b"", oid + b" missing\n", good[:-1], good[:-2], good.replace(b" 3", b" 2"),
                    good.replace(b"blob", b"tree"), good.replace(b"abc", b"def"), good.replace(oid, b"d" * 40)):
            with self.assertRaises(ValueError):
                read_blob(io.BytesIO(bad), oid)

    def test_public_archive_must_authenticate_before_unpack(self):
        script = HERE / "integration-20261209/bootstrap_runtime.sh"
        (self.temp / "lean-4.35.0-linux.tar.zst").write_bytes(b"invalid")
        result = subprocess.run(["bash", script, "compact", self.temp / "install", self.temp / "out"],
                                env=dict(os.environ, STEP4_RELEASE_DIR=str(self.temp)),
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b"FAILED", result.stdout)
        self.assertFalse((self.temp / "out/authentication").exists())


if __name__ == "__main__":
    unittest.main()
