#!/usr/bin/env python3
"""Controls for the origin-only census; these are not Lean qualification."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import origin87_qualify as gate

REPO = Path(__file__).resolve().parents[3]


class OriginCensusControls(unittest.TestCase):
    def setUp(self):
        self.bindings = [{'name': 'Data.bound' + str(i), 'module': 'Source.Module'} for i in range(87)]
        self.valid = {'schema': 'S3_COMPILED_ORIGIN_CENSUS_V1', 'count': 87, 'bindings': self.bindings}

    def reject(self, change):
        record = copy.deepcopy(self.valid)
        change(record)
        with self.assertRaisesRegex(ValueError, 'compiled origin census'):
            gate.check_census(record, self.bindings)

    def test_exact_census(self):
        gate.check_census(self.valid, self.bindings)

    def test_missing_binding(self):
        self.reject(lambda r: r['bindings'].pop())

    def test_duplicate_binding(self):
        self.reject(lambda r: r['bindings'].__setitem__(0, r['bindings'][1]))

    def test_wrong_module(self):
        self.reject(lambda r: r['bindings'][0].__setitem__('module', 'Wrong.Source'))

    def test_reordered_bindings(self):
        self.reject(lambda r: r['bindings'].reverse())

    def test_wrong_count(self):
        self.reject(lambda r: r.__setitem__('count', 86))

    def test_extra_field(self):
        self.reject(lambda r: r.__setitem__('forged_pass', True))

    def test_probe_uses_every_actual_origin(self):
        source = gate.probe_source(self.bindings, Path('/tmp/census.json'))
        for row in self.bindings:
            self.assertEqual(source.count('(`' + row['name'] + ', `' + row['module'] + ')'), 1)
        self.assertIn('env.getModuleIdxFor? name', source)
        self.assertIn('env.header.moduleNames[idx.toNat]?', source)
        self.assertIn('unless actual == origin do throwError', source)
        self.assertNotIn('by sorry', source)

    def test_destination_is_a_lean_string(self):
        path = Path('/tmp/census-"quoted".json')
        self.assertIn(json.dumps(str(path)), gate.probe_source(self.bindings, path))

    def test_real_direct_gate_precedes_census(self):
        class Direct:
            @staticmethod
            def verify_closure(*args):
                raise ValueError('missing real direct4 proof receipt')
        with patch.object(gate, 'load_tools', return_value=(object(), Direct)):
            with self.assertRaisesRegex(ValueError, 'missing real direct4 proof receipt'):
                gate.context(Path('/repo'), '0' * 40, Path('/stage'), Path('/evidence'))

    def test_exact_direct4_verifier_is_loaded(self):
        _, direct = gate.load_tools(REPO)
        self.assertEqual(len(direct.ROOT_SELECTION), 4)
        self.assertEqual(Path(direct.__file__), REPO / gate.TOOLING / 'direct4_qualify.py')
        self.assertIn(direct.narrow.sha(Path(direct.__file__)), gate.DIRECT_REVISIONS)

    def test_unreviewed_direct4_is_not_imported(self):
        with tempfile.TemporaryDirectory(prefix='s3-origin-direct-') as name:
            repo = Path(name)
            path = repo / gate.TOOLING / 'direct4_qualify.py'
            path.parent.mkdir(parents=True)
            path.write_text('raise RuntimeError("unexpected import")\n', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'unreviewed direct4 verifier bytes'):
                gate.load_tools(repo)


if __name__ == '__main__':
    unittest.main()
