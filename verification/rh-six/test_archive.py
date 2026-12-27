"""Regression tests against the original six-route receipt bundle."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_archive as archive


class ArchiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = (archive.ARCHIVE / "summary.zip").read_bytes()
        cls.index = (archive.ARCHIVE / "index.json").read_bytes()
        cls.contents = archive.unpack(cls.data)

    def test_original(self):
        routes = archive.verify(self.data, self.index)
        self.assertEqual(len(routes), 6)
        self.assertEqual(sum(len(r["parts"]) for r in routes), 11)
        self.assertTrue(all(r["same_olean"] for r in routes))

    def test_original_bytes_required(self):
        with self.assertRaisesRegex(ValueError, "GitHub artifact"):
            archive.verify(self.data + b" ", self.index)
        with self.assertRaisesRegex(ValueError, "index.json"):
            archive.verify(self.data, self.index + b" ")

    def test_difference_in_any_paired_object_is_fatal(self):
        for route in json.loads(self.index)["routes"]:
            if route["route"] == "tensor":
                continue
            with self.subTest(route=route["route"]):
                lean, nanoda = route["parts"]
                changed = dict(nanoda, olean_sha256="a" * 64)
                with self.assertRaises(ValueError):
                    archive.summary.combine(route["route"], [lean, changed])

    def test_inventory(self):
        changed = self.contents.copy()
        del changed[next(k for k in changed if k.startswith("rh-six-strict-lean-"))]
        with self.assertRaisesRegex(ValueError, "missing rh-six-strict-lean"):
            archive.check_contents(changed)
        with self.assertRaisesRegex(ValueError, "unexpected archive contents"):
            archive.check_contents(dict(self.contents, extra=b""))

    def test_index_cannot_promote_or_relabel_receipts(self):
        index = json.loads(self.index)
        index["project_admission"] = "PASS"
        with self.assertRaisesRegex(ValueError, "index differs"):
            archive.check_contents({**self.contents, "index.json": json.dumps(index)})
        index = json.loads(self.index)
        index["routes"][0]["parts"][0]["job_url"] = index["routes"][0]["parts"][1]["job_url"]
        with self.assertRaisesRegex(ValueError, "index differs"):
            archive.check_contents({**self.contents, "index.json": json.dumps(index)})

    def test_real_receipts_reject_modified_stage_and_missing_tensor_module(self):
        for route, part, name, message in (
                ("strict", "lean", "source.json", "staging record"),
                ("tensor", "both", "tensor/modules.jsonl", "build record")):
            key = next(k for k in self.contents if k.startswith(f"rh-six-{route}-{part}-"))
            files = archive.unpack(self.contents[key])
            files[name] = b"{}"
            with self.assertRaisesRegex(ValueError, message):
                archive.source_hash(route, part, files)


if __name__ == "__main__":
    unittest.main()
