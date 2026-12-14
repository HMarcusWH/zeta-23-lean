"""DRAFT controls for the closed hosted qualification matrices and artifact join."""

import fnmatch
from pathlib import Path
import re
import unittest

import qualify_research as native
import replay_research as research


class WorkflowControls(unittest.TestCase):
    def setUp(self):
        draft = native.HERE.parent / "step4-pr340-research.yml"
        directory = draft.parent if draft.is_file() else native.HERE.parents[1] / ".github/workflows"
        self.main = (directory / "step4-pr340-research.yml").read_text()
        self.pair = (directory / "step4-pr340-native-pair.yml").read_text()

    def test_exact_three_stock_and_ten_bounded_alternate_scopes(self):
        stock = re.findall(r"scope: \[([^\]]+)\]", self.main)
        self.assertEqual(len(stock), 1)
        self.assertEqual(tuple(part.strip() for part in stock[0].split(",")), native.SCOPES)
        alternate = re.findall(r"^\s+- (pr340-\S+-part-\d+)$", self.main, re.MULTILINE)
        self.assertEqual(tuple(alternate), native.PARTITIONS)
        self.assertIn("repeat: [a, b]", self.pair)
        self.assertIn("scope not in accepted", self.pair)
        self.assertIn("--rebuild-dependencies", self.pair)
        self.assertIn("--runtime-receipt", self.pair)
        self.assertIn("stock) mode=verify-stock", self.pair)
        self.assertIn("alternate) mode=verify", self.pair)

    def test_nineteen_finite_matrix_rows_use_the_authentic_two_engine_epochs(self):
        entries = re.findall(r"- study: (\S+)\n\s+engine: ([^\n]+)", self.main)
        self.assertEqual(tuple(name for name, engine in entries), research.STUDIES)
        for study, engine in entries:
            self.assertEqual(engine.strip("'"), research.engine_for(study) or "")
        self.assertIn("cargo +1.85.0 fetch --locked", self.main)
        self.assertIn("RUSTUP_TOOLCHAIN: '1.85.0'", self.main)

    def test_current_attempt_download_patterns_select_only_the_32_required_inputs(self):
        names = ["pr340-native-repeat-" + scope + "-123-2" for scope in native.EXECUTION_SCOPES]
        names += ["pr340-research-" + study + "-123-2" for study in research.STUDIES]
        names += ["pr340-source-123-2", "pr340-source-123-1"]
        patterns = re.findall(r"pattern: (\S+)\$\{\{ github.run_id \}\}-\$\{\{ github.run_attempt \}\}", self.main)
        selected = {name for pattern in patterns for name in names if fnmatch.fnmatchcase(name, pattern + "123-2")}
        self.assertEqual(len(selected), 32)
        self.assertNotIn("pr340-source-123-2", selected)
        for obligation in ("SOURCE_RESULT", "STOCK_RESULT", "ALTERNATE_RESULT", "RESEARCH_RESULT"):
            self.assertIn('test "$' + obligation + '" = success', self.main)

    def test_independent_checker_and_runtime_actions_remain_pinned(self):
        for token in ("5518bf83860bab48e8d53f1f447cdd6c50c30c3f", "76e1c118b0700b4ceafe99532e887d6431625e1a",
                      "uses: ./.github/actions/step4-runtime", "python-version: '3.13'",
                      "if: inputs.campaign == 'alternate'", "epoch: host"):
            self.assertIn(token, self.pair)
        for workflow in (self.main, self.pair):
            external = re.findall(r"uses: ([^\s]+)", workflow)
            self.assertTrue(all(entry.startswith("./") or re.fullmatch(r"[^@]+@[0-9a-f]{40}", entry)
                                for entry in external))
            self.assertNotIn("continue-on-error", workflow)


if __name__ == "__main__":
    unittest.main()
