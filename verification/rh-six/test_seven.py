"""Regression checks for the exact combined run on main."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_seven as archive


class SevenReceipts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = (archive.ARCHIVE / "summary.zip").read_bytes()
        cls.index = (archive.ARCHIVE / "index.json").read_bytes()

    def test_all_seven_and_clean_native(self):
        result = archive.verify(self.data, self.index)
        self.assertEqual(len(result["routes"]), 7)
        self.assertEqual(result["project_admission"], "PENDING")
        native, = result["routes"][-1]["parts"]
        self.assertEqual((native["modules"], native["reused"]), (1705, 0))

    def test_changed_evidence(self):
        with self.assertRaisesRegex(ValueError, "summary.zip"):
            archive.verify(self.data + b" ", self.index)
        changed = json.loads(self.index)
        changed["project_admission"] = "PASS"
        with self.assertRaisesRegex(ValueError, "index.json"):
            archive.verify(self.data, json.dumps(changed).encode())

    def test_missing_first_job_and_wrong_stage(self):
        files = archive.unpack(self.data)
        name = next(k for k in files if k.startswith("rh-seven-strict-lean-"))
        del files[name]
        with self.assertRaisesRegex(ValueError, "missing rh-seven-strict-lean"):
            archive.reconstruct(files)
        old = archive.unpack((archive.ARCHIVE.parent / "51996539046/summary.zip").read_bytes())
        key = next(k for k in old if k.startswith("rh-six-strict-lean-"))
        with self.assertRaisesRegex(ValueError, "staging record"):
            archive.read_job("strict", "lean", old[key])


if __name__ == "__main__":
    unittest.main()
