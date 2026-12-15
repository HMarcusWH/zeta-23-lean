"""Check historical Step 4 eligibility and Round 4 archive boundaries."""

import ast
from pathlib import Path
import re
import subprocess
import unittest


WORKFLOWS = Path(__file__).resolve().parents[4] / ".github/workflows"
REPO = "HMarcusWH/zeta-23-lean"
LOCAL = "research/step4-local-paths-20261212"
ROUTES = "research/step4-closure-routes-20261201"
CAMPAIGNS = {"pr340": {(340, LOCAL, "main")},
             "composition-v2": {(340, LOCAL, ROUTES), (333, ROUTES, "main")}}
JOBS = ("source", "stock", "alternate", "research")


def workflow(name):
    return (WORKFLOWS / f"step4-{name}-research.yml").read_text(encoding="utf-8")


def eligible(condition, event):
    """Interpret just the equality and boolean operators used in these guards."""
    def visit(node):
        if isinstance(node, ast.BoolOp):
            combine = all if isinstance(node.op, ast.And) else any
            return combine(visit(child) for child in node.values)
        if isinstance(node, ast.Compare) and len(node.ops) == 1 and isinstance(node.ops[0], ast.Eq):
            return visit(node.left) == visit(node.comparators[0])
        if isinstance(node, ast.Attribute):
            return event.get(ast.unparse(node), "")
        if isinstance(node, ast.Constant):
            return node.value
        raise ValueError(f"Unexpected eligibility expression {ast.dump(node)}")

    expression = condition.replace("&&", "and").replace("||", "or")
    return visit(ast.parse(expression, mode="eval").body)


class HistoricalGuards(unittest.TestCase):
    def test_aggregate_runs_even_after_skips_only_for_the_source_event(self):
        for name in CAMPAIGNS:
            text = workflow(name)
            source, = re.findall(r"^  source:\n    if: >-\n      (.+)$", text, re.M)
            aggregate, = re.findall(r"^  aggregate:\n    if: >-\n      (.+)$", text, re.M)
            self.assertEqual(aggregate, f"always() && ({source})", name)
            self.assertNotIn("continue-on-error", text)

    def test_matching_pr_only_in_its_original_repository(self):
        prefix = "github.event.pull_request."
        for name, allowed in CAMPAIGNS.items():
            source, = re.findall(r"^  source:\n    if: >-\n      (.+)$", workflow(name), re.M)
            for case in [(340, LOCAL, "main"), (340, LOCAL, ROUTES), (333, ROUTES, "main"),
                         (341, LOCAL, "main"), (341, LOCAL, ROUTES), (341, ROUTES, "main"),
                         (340, "unrelated", "main"), (333, LOCAL, "main")]:
                number, head, base = case
                event = {"github.repository": REPO, "github.event_name": "pull_request",
                         prefix + "number": number, prefix + "head.ref": head, prefix + "base.ref": base,
                         prefix + "head.repo.full_name": REPO, prefix + "base.repo.full_name": REPO}
                self.assertEqual(eligible(source, event), case in allowed, (name, case))
                for key in ("github.repository", prefix + "head.repo.full_name", prefix + "base.repo.full_name"):
                    self.assertFalse(eligible(source, {**event, key: "fork/project"}), (name, case, key))

    def test_matching_operations_push_only(self):
        for name in CAMPAIGNS:
            source, = re.findall(r"^  source:\n    if: >-\n      (.+)$", workflow(name), re.M)
            for branch in (*CAMPAIGNS, "unrelated"):
                event = {"github.repository": REPO, "github.event_name": "push",
                         "github.ref": f"refs/heads/ops/step4-{branch}-qualification"}
                self.assertEqual(eligible(source, event), branch == name)
                self.assertFalse(eligible(source, {**event, "github.event_name": "workflow_dispatch"}))
                self.assertFalse(eligible(source, {**event, "github.repository": "fork/project"}))

    def test_applicable_aggregate_rejects_each_missing_result(self):
        for name in CAMPAIGNS:
            aggregate = workflow(name).split("\n  aggregate:\n")[1]
            self.assertIn("    needs: [source, stock, alternate, research]\n", aggregate)
            success = {job.upper() + "_RESULT": "success" for job in JOBS}
            for job, key in zip(JOBS, success):
                self.assertIn("      " + key + ": ${{ needs." + job + ".result }}\n", aggregate)
            script, = re.findall(r"^      - name: Require every [^\n]+\n        run: \|\n"
                                 r"((?:          [^\n]+\n)+)", aggregate, re.M)
            self.assertEqual(script, "".join(f'          test "${key}" = success\n' for key in success))
            for key in success:
                for result in ("success", "failure", "skipped", "cancelled"):
                    run = subprocess.run(["bash", "-e", "-c", script], env={**success, key: result})
                    self.assertEqual(run.returncode, 0 if result == "success" else 1, (name, key, result))


class ArchivedMathematicsReceipts(unittest.TestCase):
    """Only the nested mathematics result uses the native evidence codec."""

    def check_rejection(self, raw, expected, *, stale=False, worker=b'{"production":true}', outer=None):
        import json
        from hashlib import sha256
        from tempfile import TemporaryDirectory
        from research.RHRC.integration.opica_composition import cli
        from research.RHRC.integration.opica_composition.canonical import ContractError

        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            folder = root / ("mathematics-native-independent-" + "a" * 32)
            (folder / "native").mkdir(parents=True)
            result = folder / "native/result.json"
            result.write_bytes(raw)
            (folder / "worker-config.json").write_bytes(worker)
            report = {
                "schema": "OPICA_MATHEMATICAL_SUPPORT_QUALIFICATION_V2",
                "status": "PASS_MATHEMATICAL_SUPPORT",
                "gate_sha256": cli.file_hash(cli.REPO / "research/RHRC/integration/opica_round4/math_gate.py"),
                "worker_config_sha256": sha256(worker).hexdigest(),
                "native_result_sha256": sha256(raw).hexdigest(),
                "native_result_binding": {"path": "native/result.json", "module_count": 0,
                                          "declaration_count": 0, "semantic_mutation_count": 0},
            }
            (folder / "result.json").write_bytes(json.dumps(report).encode() if outer is None else outer)
            manifest, _ = cli.seal_evidence_tree(root)
            if stale:
                result.write_bytes(raw + b" ")
            exp = {"requested_commit": "a" * 40, "requested_tree": "b" * 40}
            with self.assertRaisesRegex(ContractError, expected):
                cli._verify_archived_native_receipts(cli.REPO, "MATHEMATICAL_SUPPORT", root, manifest, exp, {})

    def test_large_native_result_reaches_census_without_passing(self):
        from research.RHRC.integration.opica_composition import canonical as c

        # Deliberately incomplete. Its zero counts bind to the outer receipt but fail the real census.
        payload = {"schema": "OPICA4_CURRENT_SOURCE_MATH_GATE_V1", "module_count": 0,
                   "declaration_count": 0, "semantic_mutation_count": 0, "worker": {"production": True},
                   "status": "PASS", "execution_mode": "PRODUCTION_ISOLATED",
                   "authority": "CURRENT_SOURCE_ISOLATED_NATIVE_SUPPORT",
                   "head": "a" * 40, "committed_tree": "b" * 40}
        large = c.native_evidence_bytes({**payload, "module_records": [0] * c.MAX_NODES})
        with self.assertRaisesRegex(c.ContractError, "JSON structural budget exceeded"):
            c.load_bytes(large)
        census = "Independent complete mathematical census/authority differs"
        self.check_rejection(large, census)
        self.check_rejection(c.canonical_bytes(payload) + b" " * c.MAX_BYTES, census)
        self.check_rejection(large, "Archived native record changed", stale=True)

    def test_ordinary_envelope_and_worker_retain_small_budget(self):
        from research.RHRC.integration.opica_composition import canonical as c

        large = c.native_evidence_bytes({"items": [0] * c.MAX_NODES})
        for field in ("outer", "worker"):
            with self.subTest(field=field):
                self.check_rejection(b"{}", "JSON structural budget exceeded", **{field: large})

    def test_native_receipt_rejects_malformed_and_wrong_schema(self):
        for raw, reason in ((b'{"x":0,"x":1}', "duplicate native JSON key"),
                            (b'{"x":1.5}', "native floats/nonfinite forbidden"),
                            (b'{"x":NaN}', "native floats/nonfinite forbidden"),
                            (b"9" * 257, "native integer budget exceeded"),
                            (b"[" * 65 + b"0" + b"]" * 65, "native evidence structural budget exceeded"),
                            (b"\xff", "invalid native evidence JSON"),
                            (b'{"schema":"wrong"}', "Independent mathematical result schema differs"),
                            (b"[]", "Independent mathematical result schema differs")):
            with self.subTest(raw=raw):
                self.check_rejection(raw, reason)


if __name__ == "__main__":
    unittest.main()
