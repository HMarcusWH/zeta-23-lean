"""Regression controls for ordinary transfers, preflight diagnostics and batch reads."""
import copy
from contextlib import redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import compact_preflight as probes
import historical_compact as history
import retained_stage as t
from s3_execution import HERE, REPO, diagnostic, git, read_blob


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
        for module in probes.ERRORS:
            head, row = probes.repair_record(module)
            old = git("show", head + ":" + row["path"])
            self.assertEqual(hashlib.sha256(old).hexdigest(), row["preimage_sha256"])
            self.assertEqual(t.sha256(REPO / row["path"]), row["postimage_sha256"])

    def test_direct_driver_split_preserves_both_authenticated_sources(self):
        frozen = git("show", "9f62bf89b4e86adcdfea155c2322859bed000bdd:verification/step4-pr333/s3_direct.py")
        optimized = git("show", "d50f2d2131e7ea8579773dffb3b2b1ada46a4101:verification/step4-pr333/s3_direct.py")
        self.assertEqual((HERE / "s3_direct.py").read_bytes(), frozen)
        self.assertEqual((HERE / "s3_execution.py").read_bytes(), optimized)
        shell = (HERE / "qualify_s3_direct.sh").read_text()
        self.assertEqual(shell.count('"$here/s3_execution.py"'), 3)
        self.assertNotIn('"$here/s3_direct.py"', shell)
        shared = (HERE / "qualify_shared.py").read_bytes()
        self.assertEqual(shared, git("show", "d50f2d2131e7ea8579773dffb3b2b1ada46a4101:verification/step4-pr333/qualify_shared.py"))
        self.assertEqual((HERE / "qualify_shared_execution.py").read_bytes(),
                         shared.replace(b"from s3_direct import", b"from s3_execution import"))

    def test_comparison_repair_transition_rejects_source_drift(self):
        with patch.object(probes, "sha256", return_value="0" * 64):
            with self.assertRaisesRegex(ValueError, "transition changed"):
                probes.repair_record(probes.ROW)

    def test_comparison_successor_preserves_both_failures_and_the_header(self):
        records = probes.repair_records(probes.ROW)
        self.assertEqual([r["diagnostic_head"] for r in records], [
            "d50f2d2131e7ea8579773dffb3b2b1ada46a4101",
            "13e4207ddcead55a5bea264cd971a5e405fe0738"])
        self.assertEqual([r["diagnostic"] for r in records], [
            ":40:32: error: Type mismatch", ":40:21: error: Application type mismatch"])
        latest = records[-1]
        after = (REPO / latest["path"]).read_bytes()
        for row in records:
            before = git("show", row["diagnostic_head"] + ":" + row["path"])
            self.assertEqual(hashlib.sha256(before).hexdigest(), row["preimage_sha256"])
            probes.check_row_header(latest, before, after)
        self.assertIn(b"hrow.ne'", after)
        self.assertNotIn(b"D.finrank_rows_ne_zero", after)
        self.assertEqual((HERE / probes.ROW_REPAIR).read_bytes(),
                         git("show", latest["diagnostic_head"] +
                             ":verification/step4-pr333/" + probes.ROW_REPAIR))

    def probe_records_copy(self):
        base = self.temp / "probe-records"
        for path in (probes.ROW_REPAIR, probes.ROW_SUCCESSOR,
                     "r3-research-intake-20261212/CI_REPAIRS.json",
                     "expected/ComparisonFormsOfRowPosExpected.lean"):
            target = base / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((HERE / path).read_bytes())
        return base

    def test_comparison_successor_rejects_wrong_chain_and_authority(self):
        base = self.probe_records_copy()
        latest_path = base / probes.ROW_SUCCESSOR
        original = json.loads(latest_path.read_bytes())
        changes = {
            "schema": "STEP4_COMPARISON_FORMS_REPAIR_V1",
            "path": probes.SELECTOR.replace(".", "/") + ".lean",
            "proof_acceptance": True,
            "literal_headers_unchanged": False,
            "previous_repair": {"path": probes.ROW_REPAIR, "sha256": "0" * 64},
            "historical_ledger_sha256": "0" * 64,
            "preimage_blob": "0" * 40,
            "preimage_sha256": "0" * 64,
            "diagnostic": probes.ERRORS[probes.ROW],
            "diagnostic_tree": "0" * 40,
        }
        for key, value in changes.items():
            latest_path.write_text(json.dumps({**original, key: value}))
            digest = t.sha256(latest_path)
            with self.subTest(field=key), patch.object(probes, "HERE", base), \
                    patch.object(probes, "ROW_SUCCESSOR_SHA256", digest):
                with self.assertRaisesRegex(ValueError, "predecessor differs|diagnostic tree differs"):
                    probes.repair_record(probes.ROW)

    def test_comparison_fixture_is_literal_and_bound_to_the_global_candidate(self):
        _, row = probes.repair_record(probes.ROW)
        fixture = (HERE / row["expected_fixture"]["path"]).read_text()
        root, = probes.DECLS[probes.ROW]
        self.assertNotIn("import " + probes.ROW, fixture)
        self.assertNotIn(root, fixture)
        consumer = probes.row_consumer(row)
        self.assertIn("(hrow : 0 < D.rowDim)", fixture)
        self.assertIn("Meta.isDefEq actual wanted", consumer)
        self.assertIn("getConstInfo `" + root, consumer)
        self.assertIn("mkConst `" + root, consumer)
        self.assertNotIn("Step4PR333Preflight.", consumer)
        self.assertNotIn("#check @", consumer)
        self.assertEqual(consumer.count(probes.MARKER), 1)
        base = self.probe_records_copy()
        expected = base / row["expected_fixture"]["path"]
        expected.write_text(fixture.replace("0 < D.rowDim", "0 ≤ D.rowDim"))
        with patch.object(probes, "HERE", base), self.assertRaisesRegex(ValueError, "fixture changed"):
            probes.row_consumer(row)

    def test_comparison_header_rejects_changed_row_premise(self):
        head, row = probes.repair_record(probes.ROW)
        before = git("show", head + ":" + row["path"])
        after = (REPO / row["path"]).read_bytes()
        for replacement in (b"(hrow : 0 <= D.rowDim)", b"(hrow : D.rowDim = 0)"):
            changed = after.replace(b"(hrow : 0 < D.rowDim)", replacement)
            with self.subTest(premise=replacement), self.assertRaisesRegex(ValueError, "header changed"):
                probes.check_row_header(row, before, changed)

    def test_comparison_preflight_requires_both_rejections_and_exact_type_evidence(self):
        records = probes.repair_records(probes.ROW)
        row = records[-1]
        stage = self.temp / "stage"
        source = stage / row["path"]
        source.parent.mkdir(parents=True)
        source.write_bytes((REPO / row["path"]).read_bytes())
        obj = stage / ".lake/build/lib/lean" / Path(row["path"]).with_suffix(".olean")
        obj.parent.mkdir(parents=True)
        obj.write_bytes(b"mock compiler object")
        (stage / "lakefile.toml").write_text("mock compact configuration")
        by_head = {r["diagnostic_head"]: r for r in records}
        real_run = subprocess.run
        for mode in ("valid", "missing-type", "unexpected-axiom", "control-succeeds", "wrong-diagnostic"):
            out = self.temp / mode
            out.mkdir()
            seen = []

            def consumer_run(_stage, _out, name, _command):
                log = _out / (name + ".log")
                root, = probes.DECLS[probes.ROW]
                text = "" if mode == "missing-type" else probes.MARKER + "\n"
                axiom = "sorryAx" if mode == "unexpected-axiom" else "Classical.choice"
                log.write_text(text + f"'{root}' depends on axioms: [{axiom}]\n")
                return log

            def historical_run(command, **kwargs):
                if command[0] == "git":
                    return real_run(command, **kwargs)
                head = Path(next(s.removeprefix("--root=") for s in command if s.startswith("--root="))).name
                seen.append(head)
                error = "wrong error" if mode == "wrong-diagnostic" else by_head[head]["diagnostic"]
                kwargs["stdout"].write(("ComparisonFormsOfRowPos.lean" + error + "\n").encode())
                return SimpleNamespace(returncode=0 if mode == "control-succeeds" else 1)

            with self.subTest(mode=mode), \
                    patch.object(probes, "direct_elaboration_profile", return_value={"epoch": "compact"}), \
                    patch.object(probes, "direct_elaboration_args", return_value=[]), \
                    patch.object(probes, "run", side_effect=consumer_run), \
                    patch.object(probes.subprocess, "run", side_effect=historical_run), \
                    redirect_stdout(io.StringIO()):
                if mode == "valid":
                    probes.check_leaf(stage, out, probes.ROW)
                    self.assertEqual(seen, list(by_head))
                    receipt = json.loads((out / "ComparisonFormsOfRowPos-preflight.json").read_bytes())
                    self.assertEqual(len(receipt["historical_controls"]), 2)
                    self.assertEqual(receipt["consumer"]["kind"], "literal-exact-type-and-axioms")
                    self.assertFalse(receipt["proof_acceptance"])
                else:
                    with self.assertRaisesRegex(ValueError, "type or axiom check failed|wrong failure"):
                        probes.check_leaf(stage, out, probes.ROW)
                    self.assertFalse((out / "ComparisonFormsOfRowPos-preflight.json").exists())

    def historical_repository(self):
        root = self.temp / "historical-source"
        subprocess.run(["git", "init", "-q", root], check=True)
        for value in ("first", "second", "third"):
            (root / "source").write_text(value)
            history.git(root, "add", "source")
            history.git(root, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                        "commit", "-qm", value)
        return root, history.git(root, "rev-parse", "HEAD").decode().strip()

    def test_historical_shallow_fetch_is_isolated_from_source(self):
        root, head = self.historical_repository()
        before = history.source_identity(root)
        worktrees = history.git(root, "worktree", "list", "--porcelain")
        with history.isolated_checkout(root, head, self.temp) as (checkout, temporary, record):
            child = temporary / "frozen-child"
            history.git(checkout, "worktree", "add", "--detach", str(child), head)
            history.git(child, "fetch", "--no-tags", "--depth", "1", "origin", head)
            self.assertEqual(history.git(child, "rev-parse", "--is-shallow-repository").strip(), b"true")
            self.assertEqual(history.source_identity(root), before)
            self.assertEqual(record["source"], before)
            self.assertEqual(record["historical"]["head"], head)
            self.assertFalse(record["proof_acceptance"])
        self.assertFalse(temporary.exists())
        self.assertEqual(history.source_identity(root), before)
        self.assertEqual(history.git(root, "worktree", "list", "--porcelain"), worktrees)

    def test_historical_checkout_rejects_changed_source(self):
        root, head = self.historical_repository()
        with self.assertRaisesRegex(ValueError, "changed the source history"):
            with history.isolated_checkout(root, head, self.temp):
                history.git(root, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                            "commit", "--allow-empty", "-qm", "unexpected source mutation")

    def test_historical_checkout_requires_complete_exact_history(self):
        root, head = self.historical_repository()
        with self.assertRaisesRegex(ValueError, "exact commit"):
            with history.isolated_checkout(root, "HEAD", self.temp):
                self.fail("symbolic historical identity was accepted")
        shallow = self.temp / "shallow"
        subprocess.run(["git", "clone", "--quiet", "--depth", "1", root.as_uri(), str(shallow)], check=True)
        with self.assertRaisesRegex(ValueError, "complete source history"):
            with history.isolated_checkout(shallow, head, self.temp):
                self.fail("shallow source history was accepted")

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
