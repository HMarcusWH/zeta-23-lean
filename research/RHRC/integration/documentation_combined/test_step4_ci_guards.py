"""Check historical Step 4 job eligibility and the four required results."""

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


if __name__ == "__main__":
    unittest.main()
