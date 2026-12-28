"""Regression and rejection controls for the isolated build. No proof evidence."""
from contextlib import redirect_stdout
from fractions import Fraction
import graphlib
import io
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = build.driver()
        cls.extra = json.loads((build.HERE / 'c1-sources.json').read_text())

    def test_exact_imports(self):
        for name, deps in {
            'NativeTensor.S5': ['NativeTensor.Compare', 'Zeta23.Step4Compression.Native.S5.LongRateComplete'],
            'NativeTensor.C1': ['NativeTensor.Compare',
                                'Zeta23.OPICATerminal.Analytic.LiteralRampBound.DisplacementBound',
                                'Zeta23.RHReference.CompactEnergyClosure'],
            'NativeTensor.Finish': ['NativeTensor.C1'],
        }.items():
            text = (build.HERE / self.old.module_file(name)).read_text()
            self.assertEqual(build.check_source(self.old, name, self.old.strip_lean_comments(text)), deps)

    def test_supplier_escapes(self):
        for token in ['tensor_rh', 'displacement_zero_iff_stock_rh.mp', 'RiemannHypothesis',
                      'CriticalLine.riemannHypothesis', 'primeTarget', 'native_decide',
                      'tensor_critical_line', 'sorry', 'axiom gap : False', 'run_cmd', 'admit']:
            with self.subTest(token=token), self.assertRaises(ValueError):
                build.check_source(self.old, 'NativeTensor.S5', token)

    def test_reject_transfer_imports(self):
        for m in ['S5Transfer.Closed', 'S5Transfer.Tensor', 'Zeta23Arithmetic.Main',
                  'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Target',
                  'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem']:
            with self.subTest(module=m), self.assertRaises(ValueError):
                build.check_source(self.old, 'NativeTensor.Witness', 'import ' + m)

    def test_bad_terminal(self):
        with self.assertRaises(ValueError):
            build.check_source(self.old, 'NativeTensor.Finish', 'import NativeTensor.S5')

    def test_isolation(self):
        graph = {'NativeTensor.S5': ['NativeTensor.Compare'],
                 'NativeTensor.Compare': ['NativeTensor.Witness'],
                 'NativeTensor.Witness': [],
                 'NativeTensor.C1': ['NativeTensor.Compare', 'Receiver'],
                 'Receiver': ['Upper'], 'Upper': []}
        extra = {'Receiver', 'Upper'}
        build.check_graph(graph, 'c1', extra)
        with self.assertRaises(ValueError):
            build.check_graph(graph, 'c1', extra | {'orphan'})
        graph['Receiver'].append('NativeTensor.S5')
        with self.assertRaisesRegex(ValueError, 'must not depend'):
            build.check_graph(graph, 'c1', extra)
        graph['Receiver'].pop()
        graph['NativeTensor.S5'].append('Upper')
        with self.assertRaisesRegex(ValueError, 'C1 inputs'):
            build.check_graph(graph, 'c1', extra)
        graph['Upper'].append('NativeTensor.S5')
        with self.assertRaises(graphlib.CycleError):
            build.check_graph(graph, 'c1', extra)

    def test_failed_prerequisite(self):
        stream = io.StringIO()
        with redirect_stdout(io.StringIO()), self.assertRaisesRegex(ValueError, 'blocked 2'):
            build.schedule({'a': [], 'b': ['a'], 'c': ['b'], 'd': []}, set(), 2,
                           lambda m: dict(module=m, exit=int(m == 'a')), stream)
        self.assertEqual({json.loads(s)['module'] for s in stream.getvalue().splitlines()}, {'a', 'd'})

    def test_existing_locks(self):
        self.assertEqual(len(self.extra), 312)
        for m, want in self.extra.items():
            raw = (build.REPO / self.old.module_file(m)).read_bytes()
            self.assertEqual(build.digest(raw), want)
        with self.assertRaises(ValueError):
            self.old.apply_port('A', 'x', {'A': [('nonexistent', 'y')]})

    def test_margin_examples(self):
        for d in [Fraction(1, 10**k) for k in range(121)] + [Fraction(k, 167) for k in range(1, 600)]:
            t = min(d / 12, Fraction(1, 8))
            self.assertTrue(0 < t <= Fraction(1, 8) and 3 * t < d)
            self.assertTrue(0 < d / 2 < d)
        self.assertEqual(1 - 3 * Fraction(1, 3), 0)


if __name__ == '__main__':
    unittest.main(verbosity=2)
