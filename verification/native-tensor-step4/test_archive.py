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


if __name__ == "__main__":
    unittest.main()
