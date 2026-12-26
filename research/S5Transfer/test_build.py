"""Regression tests for the offline build gates. No compiler or network required."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build


class GateTests(unittest.TestCase):
    def test_exact_context(self):
        patches = {'A': [('theorem one', 'theorem two')]}
        self.assertEqual(build.apply_port('A', 'theorem one', patches), 'theorem two')
        self.assertEqual(build.apply_port('A', 'theorem one\r\n', patches), 'theorem two\n')
        for s in ['none', 'theorem one\ntheorem one']:
            with self.assertRaisesRegex(ValueError, 'port context'):
                build.apply_port('A', s, patches)

    def test_tensor_port(self):
        src = 'import Mathlib\ntheorem t : True := True.intro'
        patch = {'OAI.F': [('import Mathlib\n', 'import Mathlib.Tactic\n')]}
        self.assertIn('Mathlib.Tactic', build.apply_port('OAI.F', src, patch))
        patch['OAI.F'].append(('True.intro', 'by trivial'))
        with self.assertRaisesRegex(ValueError, 'Mathlib imports only'):
            build.apply_port('OAI.F', src, patch)

    def test_forbidden_imports(self):
        for name in build.PROHIBITED:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'unapproved'):
                build.graph([name + ('Injected' if name.endswith('.') else '.Injected')], {})

    def test_reports(self):
        ok = "'A' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertEqual(build.print_axioms(ok, ['A']), {'A': sorted(build.AXIOMS)})
        self.assertEqual(build.print_axioms("'A' does not depend on any axioms", ['A']), {'A': []})
        for case in ['', ok + ok, ok.replace('propext', 'sorryAx'), ok.replace('Quot.sound', 'A.helper')]:
            with self.assertRaises(ValueError):
                build.print_axioms(case, ['A'])

    def test_source_mismatch(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d)
            lock = {'files': {'file': '0' * 64}}
            (base / 'sources.json').write_text(json.dumps(lock))
            (base / 'port.json').write_text('{}')
            (base / 'file').write_text('changed')
            with patch.object(build, 'HERE', base), patch.object(build, 'REPO', base):
                with self.assertRaisesRegex(ValueError, 'source mismatch'):
                    build.validate_sources()

    def test_no_proof_shortcuts(self):
        with tempfile.TemporaryDirectory() as d, patch.object(build, 'HERE', Path(d)):
            p = Path(d) / 'S5Transfer/Example.lean'
            p.parent.mkdir()
            for s in ['axiom trust : False', 'theorem t : True := by sorry',
                      'theorem t : True := by native_decide', 'theorem t : True := by admit']:
                p.write_text(s)
                with self.assertRaisesRegex(ValueError, 'escape'):
                    build.graph(['S5Transfer.Example'], {})
            p.write_text('/- nested /- sorry -/ comment -/\ntheorem t : True := True.intro')
            self.assertEqual(build.graph(['S5Transfer.Example'], {})[0], {'S5Transfer.Example': []})


if __name__ == '__main__':
    unittest.main()
