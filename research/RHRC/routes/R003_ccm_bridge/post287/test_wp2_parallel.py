"""Scheduler regressions. Real enclosures are checked separately at 192 bits."""
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest

import wp2_parallel as p


class CoverageTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        self.initial = p.serial.source_input_digests()

    def submit(self, order, deadline=float("inf")):
        rows = ({"cell_Q": q, "accepted_count": 0, "intervals": [], "unresolved": ["test"]}
                for q in order)
        with contextlib.redirect_stdout(io.StringIO()):
            return p.collect(self.path, rows, self.initial, 128, deadline)

    def test_partial_or_duplicate(self):
        for order in (p.CELLS[:-1], p.CELLS + (15,), (1,) + p.CELLS):
            with self.assertRaises(ValueError):
                self.submit(order)
            self.assertFalse((self.path / "manifest.json").exists())

    def test_timeout_and_single_worker(self):
        tasks = [(q, 128, 1, 1, 0) for q in p.CELLS]
        result = list(p.ordered_cells(tasks, 1))
        self.assertEqual(list(p.ordered_cells(tasks, 2)), result)
        self.assertTrue(all(c["unresolved"][0]["reason"] == "RESOURCE_LIMIT" for c in result))
        self.assertEqual(self.submit(p.CELLS, 0), 2)
        manifest = json.loads((self.path / "manifest.json").read_text())
        self.assertEqual(manifest["status"], "UNRESOLVED")
        self.assertEqual(manifest["interval_records"], 0)


if __name__ == "__main__":
    unittest.main()
