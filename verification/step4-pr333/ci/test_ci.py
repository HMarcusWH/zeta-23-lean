"""Regression and rejection cases for nonauthoritative build planning."""

from hashlib import sha256
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_plan
import permansson
import workflow_matrix
from research.RHRC.integration.documentation_combined import merge_all_scope as scope

BASE, HEAD, MERGE = ("1" * 40, "2" * 40, "3" * 40)


class HistoricalBaseline(unittest.TestCase):
    def test_isolation_policy_ancestry_and_cleanup(self):
        tree = {"proof": ("100644", "blob", HEAD)}
        identities = [scope.COMMON_TREE, scope.DIRECT_TREE, scope.BASE_TREE, scope.COMMON]

        def inspect(repo):
            rows, active, archive = scope.baseline(repo)
            rows.clear()
            active.clear()
            archive["facts"].clear()
            self.assertEqual(scope.baseline(repo), (tree, {"derived"}, {"facts": ["review"]}))
            with patch.object(scope.combined, "read_policy", return_value={"policy": "changed"}):
                scope.baseline(repo)
            with self.assertRaisesRegex(ValueError, "fork"):
                scope.baseline(repo)
            raise RuntimeError("interrupted")

        with (patch.object(scope, "_inspect_committed_tree", side_effect=inspect),
              patch.object(scope, "_build_baseline", return_value=(tree, {"derived"}, {"facts": ["review"]})) as run,
              patch.object(scope.combined, "value", side_effect=identities * 3 + identities[:3] + [MERGE]),
              patch.object(scope.combined, "read_policy", return_value={"policy": "original"})):
            with self.assertRaisesRegex(RuntimeError, "interrupted"):
                scope.inspect_committed_tree(Path.cwd())
            self.assertIsNone(scope._baseline_cache.get())
            self.assertEqual(run.call_count, 2)


class PermanssonScope(unittest.TestCase):
    def check(self, paths, *, parents=(MERGE, BASE, HEAD), event="pull_request"):
        with patch.object(permansson, "git", side_effect=[" ".join(parents).encode(),
                                                       "\0".join(paths).encode() + b"\0"]):
            return permansson.disposition(event, BASE, HEAD, MERGE)

    def test_unchanged_inputs_only(self):
        self.assertEqual(self.check(["docs/README.md", "docs/new\nname.md"]), "verified-unchanged")
        for path in [*permansson.INPUTS, *permansson.SOURCES, "Mathlib/Test.lean",
                     "verification/step4-pr333/ci/permansson.py", "Zeta23/Permansson/Another.lean"]:
            with self.subTest(path=path):
                self.assertEqual(self.check(["docs/README.md", path]), "full")
        self.assertEqual(self.check([], parents=(MERGE, HEAD, BASE)), "full")
        self.assertEqual(self.check([], event="workflow_dispatch"), "full")
        with patch.object(Path, "read_bytes", return_value=b"import New.Dependency"):
            self.assertEqual(self.check([]), "full")


class Plan(unittest.TestCase):
    def test_collect_deleted_renamed_and_new_consumers(self):
        old = {"Zeta23/A.lean": BASE, "Zeta23/B.lean": HEAD}
        new = {"Zeta23/Renamed.lean": BASE, "Zeta23/C.lean": MERGE}
        batch = b""
        for oid, source in ((BASE, b""), (HEAD, b"import Zeta23.A"), (MERGE, b"public import Zeta23.B")):
            batch += f"{oid} blob {len(source)}\n".encode() + source + b"\n"
        with patch.object(build_plan, "git", return_value=batch) as git:
            edges = build_plan.reverse_edges([old, new])
            self.assertEqual(git.call_args.kwargs["data"].count(BASE.encode()), 1)
        self.assertEqual(build_plan.closure({"Zeta23.A"}, edges), ["Zeta23.A", "Zeta23.B", "Zeta23.C"])

    def test_full_build_on_missing_unknown_and_shared_inputs(self):
        for path in ("lean-toolchain", "lakefile.toml", ".github/workflows/rhrc.yml", "unseen", "build.sh"):
            self.assertTrue(build_plan.shared_or_unknown(path))
        result = build_plan.observe("HEAD", HEAD)
        self.assertTrue(result["recommend_full_build"])
        self.assertEqual(result["authorized_skips"], [])

    def test_no_diff_limit_or_approval(self):
        entries = [f"docs/{i}.md" for i in range(1200)] + ["lean-toolchain"]
        with (patch.object(build_plan, "tree", return_value={build_plan.SCOPE: BASE}),
              patch.object(build_plan, "git", side_effect=["\0".join(entries).encode(),
                                                          b'{"generated":["research/RHRC/graph/X"]}'])):
            result = build_plan.observe(BASE, HEAD)
        self.assertEqual(len(result["changed_paths"]), len(entries))
        self.assertEqual(result["shared_or_unknown_inputs"], ["lean-toolchain"])
        self.assertFalse(result["proof_acceptance"])


class Evidence(unittest.TestCase):
    def test_stale_rejected_and_incomplete(self):
        spec = dict(workflow="exact.yml", job="source", source_sha=HEAD, run_id=3, run_attempt=2,
                    review="approved", files={"evidence": sha256(b"result").hexdigest()})
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            with self.assertRaises(ValueError):
                workflow_matrix.preflight(spec, spec, path)
            file = path / "evidence"
            file.write_bytes(b"result")
            self.assertFalse(workflow_matrix.preflight(spec, spec, path)["release_authorized"])
            for edit in ({"source_sha": BASE}, {"run_attempt": 1}, {"review": "rejected"},
                         {"run_attempt": 2.0}, {"files": {}}):
                with self.assertRaises(ValueError):
                    workflow_matrix.preflight(spec, {**spec, **edit}, path)
            rejected = {**spec, "review": "rejected"}
            with self.assertRaises(ValueError):
                workflow_matrix.preflight(rejected, rejected, path)
            file.write_bytes(b"stale")
            with self.assertRaises(ValueError):
                workflow_matrix.preflight(spec, spec, path)
            with self.assertRaises(ValueError):
                workflow_matrix.unique([("run_attempt", 1), ("run_attempt", 2)])


if __name__ == "__main__":
    unittest.main()
