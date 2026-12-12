"""Regression tests for the Lean build helpers. These tests certify no proof."""

import contextlib
from io import StringIO
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from research.RHRC.tools import axiom_audit as audit
from research.RHRC.tools import check_lean_aggregate_imports as imports
from research.RHRC.tools import profile_lean_modules as profiler


class AuditTests(unittest.TestCase):
    def test_one_environment_and_ordered_isolated_workers(self):
        with patch.object(audit.subprocess, "run") as run:
            run.return_value.returncode = 0
            self.assertEqual(audit.main(["audit", "A.lean", "B.lean"]), 0)
            run.assert_called_once()
            self.assertEqual(run.call_args.args[0][:2], ["lake", "env"])

        def elaborate(path):
            return subprocess.CompletedProcess([], 0, f"'{path}' does not depend on any axioms", "")

        output = StringIO()
        with patch.object(audit, "elaborate", side_effect=elaborate) as worker, \
                contextlib.redirect_stdout(output):
            self.assertEqual(audit.audit_modules(["A", "B", "A"], 2), 0)
            self.assertEqual(worker.call_count, 2)
        self.assertEqual(output.getvalue().splitlines(), [
            "axiom audit: A", "  A: []", "axiom audit: B", "  B: []",
            "axiom audit: A", "  A: []", "RHRC AXIOM AUDIT: PASS"])

    def test_failed_or_wrong_reports_cannot_pass(self):
        required = next(iter(audit.EXPECTED_REPORTS))
        for path, code, text, reason in [
            ("A", 0, "", "no #print"),
            (required, 0, "'unrelated' depends on axioms: [propext]", "missing mandatory"),
            ("A", 0, "'a' depends on axioms: [propext, sorryAx]", "non-standard"),
            ("A", -9, "'a' does not depend on any axioms", "elaboration failed"),
        ]:
            with self.subTest(reason=reason), contextlib.redirect_stdout(StringIO()):
                errors = audit.check_reports(path, subprocess.CompletedProcess([], code, text, ""))
                self.assertIn(reason, " ".join(errors))
        with patch.object(audit, "elaborate", side_effect=OSError("missing compiler")), \
                contextlib.redirect_stdout(StringIO()):
            self.assertEqual(audit.audit_modules(["A"], 1), 1)


class ImportAndProfileTests(unittest.TestCase):
    def test_aggregate_consumers(self):
        self.assertEqual(imports.violations("Leaf", "/- import Zeta23.CCM -/\nimport Zeta23.CCM.X"), [])
        self.assertEqual(imports.violations("Zeta23.RHRC.DeclarationDependencyExport",
                                          "import Zeta23.RHRC.RegisteredClaimBindings"), [])
        for target in imports.CONSUMERS:
            for prefix in ("import ", "public meta import all ", " import /- nested -/ "):
                with self.subTest(target=target, prefix=prefix):
                    self.assertTrue(imports.violations("Leaf", prefix + target))

    def test_library_options_override_package_defaults(self):
        config = {"moreLeanArgs": ["--tstack=400000"], "leanOptions": {"maxHeartbeats": 800000},
                  "lean_lib": [{"name": "Zeta23Arithmetic", "leanOptions": {
                      "autoImplicit": False, "maxHeartbeats": 4000000,
                      "pp": {"unicode": {"fun": True}}}}]}
        self.assertEqual(profiler.lean_options(config, "Zeta23Arithmetic.Test"), [
            "--tstack=400000", "-DautoImplicit=false", "-DmaxHeartbeats=4000000", "-Dpp.unicode.fun=true"])


class NativeSchedulingTests(unittest.TestCase):
    """Run the actual scheduler with shell doubles for the expensive external commands."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.stage = self.root / "stage"
        self.stage.mkdir()
        self.out = self.root / "result"
        self.out.mkdir()
        for folder in (self.root, self.out):
            (folder / "frontier-source.json").write_text("identical")
        (self.root / "displacement.json").write_text("identical")
        (self.root / "environment").write_text("""
function /usr/bin/time() { shift; "$@"; }
lean() {
  case "$1" in
    --version) echo 'Lean (version 4.35.0, fixture)' ;;
    --print-prefix) echo "$RUNNER_TEMP" ;;
    *) return 1 ;;
  esac
}
lake() { echo "$*" >> "$RUNNER_TEMP/invocations"; echo "$*"; }
python() {
  case "${1##*/}" in
    frontier.py) test "$2" = verify ;;
    epoch.py) echo 'pin check' ;;
    evidence.py) echo "$3 $4" >> "$RUNNER_TEMP/phases" ;;
    *) return 1 ;;
  esac
}
""")

    def schedule(self, route="both", phase="common"):
        env = dict(os.environ, BASH_ENV=str(self.root / "environment"), RUNNER_TEMP=str(self.root),
                   NATIVE_THREE_PROOF_LOCKED_RECEIPT=str(self.root / "frontier-source.json"),
                   NATIVE_THREE_PROOF_DISPLACEMENT_RECEIPT=str(self.root / "displacement.json"))
        return subprocess.run(["bash", "verification/native-three-proof/run.sh", "--route", route,
                               "--phase", phase, "--stage", str(self.stage), "--out", str(self.out),
                               "--head", "fixture"], cwd=audit.REPO, env=env, text=True, capture_output=True)

    def test_union_runs_both_route_audits(self):
        result = self.schedule()
        self.assertEqual(result.returncode, 0, result.stderr)
        commands = (self.root / "invocations").read_text().splitlines()
        self.assertEqual(sum(cmd.startswith("build ") for cmd in commands), 1)
        self.assertEqual(sum("leanchecker --verbose" in cmd for cmd in commands), 2)
        self.assertEqual((self.root / "phases").read_text().splitlines(),
                         ["common windows", "common displacement"])
        for suffix, lane, adapter in (("", "p2", "Window"), ("-displacement", "p3", "Displacement")):
            path = self.root / ("result" + suffix)
            self.assertIn(f'runLane "{lane}"', (path / "checker-source/Check.lean").read_text())
            self.assertIn("NativeDirect" + adapter + "Adapter", (path / "stock-kernel.log").read_text())

    def test_refuse_mixed_locks_and_prebuilt_objects(self):
        lock = self.root / "displacement.json"
        lock.write_text("changed")
        self.assertNotEqual(self.schedule().returncode, 0)
        lock.write_text("identical")
        objects = self.stage / ".lake/build/lib/lean"
        objects.mkdir(parents=True)
        (objects / "stale.olean").touch()
        self.assertNotEqual(self.schedule().returncode, 0)
        self.assertFalse((self.root / "invocations").exists())

    def test_independent_replay_stays_separate(self):
        for phase in ("source", "aggregate", "independent", "alternate"):
            self.assertNotEqual(self.schedule(phase=phase).returncode, 0)
        result = self.schedule("displacement", "independent")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("leanchecker --fresh", (self.out / "fresh-kernel.log").read_text())
        self.assertEqual((self.root / "phases").read_text().strip(), "independent displacement")


if __name__ == "__main__":
    unittest.main()
