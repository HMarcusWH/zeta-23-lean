"""Negative controls for the native Step 4 receipt reader."""
import importlib.util
import json
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location("archive", Path(__file__).with_name("verify_archive.py"))
a = importlib.util.module_from_spec(spec)
spec.loader.exec_module(a)


class EvidenceControls(unittest.TestCase):
    def test_artifact_pins(self):
        for pin in (a.S5, a.ORDERED):
            with self.assertRaisesRegex(ValueError, "archive differs"):
                a.archive(dict(pin, sha256="0" * 64))

    def test_kernel_evidence(self):
        with a.archive(a.ORDERED) as z:
            log = z.read("checks/native-comparator.log")
            controls = a.read(z, "checks/controls.json")
            r = a.read(z, "checks/receipt.json")
            axioms = r["axioms"]
            a.check_kernels(r, controls, log, axioms)
            for field, value in (
                    ("targets", r["targets"][:-1]), ("verdict", "FAIL"),
                    ("accepted_by", a.KERNELS[:-1]), ("axioms", {**axioms, "sorryAx": []}),
                    ("statements", dict(r["statements"], nativeC1=": True"))):
                with self.subTest(field=field), self.assertRaises(ValueError):
                    a.check_kernels({**r, field: value}, controls, log, axioms)
            with self.assertRaisesRegex(ValueError, "controls"):
                a.check_kernels(r, dict(controls, rejected=[]), log, axioms)
            truncated = log.replace(b"nanoda", b"missing")
            with self.assertRaisesRegex(ValueError, "missing nanoda"):
                a.check_kernels(dict(r, comparator_log_sha256=a.digest(truncated)), controls,
                                truncated, axioms)

    def test_boundaries(self):
        with a.archive(a.ORDERED) as z:
            for stage, name in a.ROOTS.items():
                audit = a.read(z, "build/" + stage + "-audit.json")
                raw = z.read("build/audit/" + a.PREFIX + name + ".jsonl")
                names = {json.loads(line)[1] for line in raw.splitlines()}
                origins = set(audit["project_origins"])
                a.check_dependencies(stage, names, origins)
                for modified in (names ^ {"RiemannHypothesis"}, names | {"sorryAx"},
                                 names | {"Zeta23.S5Transfer.tensor_rh"},
                                 names - {a.PREFIX + "incompatible"}):
                    with self.subTest(root=name), self.assertRaises(ValueError):
                        a.check_dependencies(stage, modified, origins)
                with self.assertRaisesRegex(ValueError, "crossover"):
                    a.check_dependencies(stage, names, origins ^ {"NativeTensor.S5"})

    def test_live_reader_refuses_incremental_archived_modules(self):
        # The historical ZIP is valid only under the pinned incremental profile.
        with a.archive(a.ORDERED) as z, self.assertRaisesRegex(ValueError, "unexpected reuse"):
            a.live(z, a.ORDERED["commit"], a.ORDERED["tree"], a.ORDERED["run"], 1)

    def test_live_summary_reads_the_finish_object_and_rejects_mixed_tools(self):
        from unittest.mock import patch
        with a.archive(a.ORDERED) as z:
            r = a.read(z, "checks/receipt.json")
            for stage in r["stages"].values():
                stage["cache_enabled"] = False
            root = json.loads(z.read("build/modules.jsonl").splitlines()[-1])
            fixture = (r, [root], {root["module"]: root["objects"]}, [], set())
            with patch.object(a, "plan", return_value=(None, None)), \
                    patch.object(a, "check_ordered", return_value=fixture) as check:
                live = a.live(z, "head", "tree", 100, 2)
                check.assert_called_once_with(z, None, None, dict(commit="head", tree="tree", run=100),
                                              attempt=2, expected_reuse=0)
                self.assertEqual(live["theorem"], a.PREFIX + "throughGeneratedPair")
                self.assertEqual(live["olean_sha256"], root["objects"]["Finish.olean"])
                r["tools"]["judge"]["version"] = "different"
                with self.assertRaisesRegex(ValueError, "toolchain"):
                    a.live(z, "head", "tree", 100, 2)


if __name__ == "__main__":
    unittest.main()
