"""Controls for preserved S34 fixture bytes and exact stage-only notation repair."""

import hashlib
import importlib.util
from pathlib import Path
import unittest


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
spec = importlib.util.spec_from_file_location("s34_fixture_compatibility_controls", HERE / "fixture_compatibility.py")
compatibility = importlib.util.module_from_spec(spec)
spec.loader.exec_module(compatibility)


class FixtureCompatibilityControls(unittest.TestCase):
    def test_only_notation_scope_changes_and_frozen_source_is_unchanged(self):
        for path, expected in compatibility.FIXTURES.items():
            original = (REPO / path).read_bytes()
            staged, receipt = compatibility.materialize(path, original)
            self.assertEqual(compatibility.blob(original), expected["original_blob"])
            self.assertEqual(compatibility.blob(staged), expected["staged_blob"])
            self.assertEqual(staged.replace(compatibility.STAGED_SCOPE, compatibility.ORIGINAL_SCOPE, 1), original)
            self.assertEqual((REPO / path).read_bytes(), original)
            self.assertEqual(receipt["original_sha256"], hashlib.sha256(original).hexdigest())
            self.assertEqual(receipt["staged_sha256"], hashlib.sha256(staged).hexdigest())
            self.assertEqual(receipt["stage_path"], expected["module"].replace(".", "/") + ".lean")

    def test_wrong_path_modified_formula_and_already_repaired_input_are_rejected(self):
        for path in compatibility.FIXTURES:
            original = (REPO / path).read_bytes()
            staged, _ = compatibility.materialize(path, original)
            for bad in (original + b"\n", original.replace(b"m49G D", b"0", 1), staged):
                with self.assertRaisesRegex(ValueError, "preimage differs"):
                    compatibility.materialize(path, bad)
            with self.assertRaisesRegex(ValueError, "unregistered"):
                compatibility.materialize("unreviewed/Expected.lean", original)

    def test_literal_mathematics_and_independent_imports_are_retained(self):
        for path in compatibility.FIXTURES:
            original = (REPO / path).read_bytes()
            staged, _ = compatibility.materialize(path, original)
            self.assertEqual([x for x in original.splitlines() if x.startswith(b"import ")],
                             [x for x in staged.splitlines() if x.startswith(b"import ")])
            self.assertEqual(original.split(b"namespace ", 1)[1], staged.split(b"namespace ", 1)[1])
            self.assertIn("⟪left,right⟫_ℂ".encode(), staged)
            self.assertNotIn(b"import Zeta23Arithmetic.Research.Step4Compression.S34.JointReceiptCompatibility", staged)


if __name__ == "__main__":
    unittest.main()
