#!/usr/bin/env python3
"""Bounded source/command-policy controls. No Lean process is executed."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
REPO = Path(os.environ.get('R3_ACTUAL7_TEST_REPO', str(HERE.parents[2]))).resolve()
spec = importlib.util.spec_from_file_location('r3_actual7_controlled_driver', HERE / 'actual7_qualify.py')
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


class ActualSevenControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mapping = driver.read(HERE / 'RankPhysicalRoots.json')
        driver.require_mapping_identity(cls.mapping)
        cls.q, cls.direct = driver.load_tools(REPO)

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='r3-actual7-test-')
        self.root = Path(self.temp.name)
        self.graph = self.root / 'graph.jsonl'

    def tearDown(self):
        self.temp.cleanup()

    def graph_data(self):
        names = {r['root'] for r in self.mapping['roots']}
        names.update(n for r in self.mapping['roots'] for n in r['required_reachable'])
        nodes = {n: {'name': n, 'module': self.mapping['origin_bindings'][n], 'kind': 'THEOREM',
                     **{c: [] for c in driver.CHANNELS}} for n in names}
        for r in self.mapping['roots']:
            nodes[r['root']]['value_refs'] = sorted(r['required_reachable'])
        return nodes

    def write_graph(self, nodes):
        with self.graph.open('w') as stream:
            for name in sorted(nodes):
                stream.write(json.dumps(nodes[name]) + '\n')
            stream.write(json.dumps({'schema': 'STEP4_DEPENDENCY_CLOSURE_V1', 'count': len(nodes),
                                     'roots': [[r['root'], r['module']] for r in self.mapping['roots']]}) + '\n')

    def audit(self, nodes):
        self.write_graph(nodes)
        context = {'roots': self.mapping['roots'], 'plan': {'project_modules':
                   sorted(set(self.mapping['origin_bindings'].values()))}}
        return driver.audit_graph(self.q, self.graph, context, self.mapping)

    def test_exact_seven_root_graph_reuses_original_auditor(self):
        with mock.patch.object(self.q, 'audit_graph', wraps=self.q.audit_graph) as call:
            result = self.audit(self.graph_data())
        self.assertEqual(call.call_count, 1)
        self.assertEqual(len(result['profiles']), 7)
        self.assertFalse(result['proof_acceptance'])

    def test_required_supplier_in_other_root_does_not_satisfy_this_root(self):
        nodes = self.graph_data()
        needle = 'bad_share_le'
        root = self.mapping['roots'][0]['root']
        nodes[root]['value_refs'].remove(needle)
        with self.assertRaisesRegex(ValueError, 'missing required actual supplier'):
            self.audit(nodes)

    def test_wrong_intermediate_origin_is_rejected(self):
        nodes = self.graph_data()
        nodes['bad_share_le']['module'] = self.mapping['candidate_modules'][0]
        with self.assertRaisesRegex(ValueError, 'wrong intermediate origin'):
            self.audit(nodes)

    def test_old_short_forms_value_path_is_rejected(self):
        nodes = self.graph_data()
        name = 'Data.short_forms'
        nodes[name] = {'name': name, 'module': 'Zeta23Arithmetic.New.Endgame.ShortAndEnough',
                       'kind': 'THEOREM', **{c: [] for c in driver.CHANNELS}}
        root = self.mapping['roots'][0]['root']
        nodes[root]['value_refs'] = sorted(nodes[root]['value_refs'] + [name])
        with self.assertRaisesRegex(ValueError, 'forbidden'):
            self.audit(nodes)

    def test_type_structural_and_accounted_instance_paths_are_checked(self):
        nodes = self.graph_data()
        root = self.mapping['roots'][0]['root']
        needles = ['bad_share_le', 'measureReal_pos_of_isLevel']
        for needle in needles:
            nodes[root]['value_refs'].remove(needle)
        nodes[root]['type_refs'] = [needles[0]]
        nodes[root]['structural_refs'] = [needles[1]]
        nodes[root]['instance_refs'] = [needles[1]]
        self.assertEqual(len(self.audit(nodes)['profiles']), 7)

    def test_unaccounted_instance_is_rejected(self):
        nodes = self.graph_data()
        root = self.mapping['roots'][0]['root']
        nodes[root]['value_refs'].remove('bad_share_le')
        nodes[root]['instance_refs'] = ['bad_share_le']
        with self.assertRaisesRegex(ValueError, 'unaccounted instance'):
            self.audit(nodes)

    def test_decoded_policy_weakening_is_rejected(self):
        mapping = copy.deepcopy(self.mapping)
        mapping['forbidden_declarations'].remove('Data.short_forms')
        with self.assertRaisesRegex(ValueError, 'decoded scope/policy changed'):
            driver.require_mapping_identity(mapping)

    def test_cli_context_must_call_real_direct4_verifier_first(self):
        gate = mock.Mock(side_effect=ValueError('PREREQUISITE_REJECTED'))
        fake_direct = SimpleNamespace(verify_closure=gate)
        with mock.patch.object(driver, 'load_tools', return_value=(object(), fake_direct)):
            with self.assertRaisesRegex(ValueError, 'PREREQUISITE_REJECTED'):
                driver.authoritative_context(REPO, 'head', self.root / 'stage', self.root / 'direct')
        gate.assert_called_once_with(REPO, 'head', self.root / 'stage', self.root / 'direct')

    def planning_inputs(self, fixture_imports_candidate=False):
        candidates = self.mapping['candidate_modules']
        prerequisite = 'Zeta23Arithmetic.New.Endgame.ShortAndEnough'
        fixtures = [f['module'] for f in self.mapping['fixtures']]
        sources = {fixtures[0]: b'FIXTURE_A', fixtures[1]: b'FIXTURE_B',
                   self.mapping['control_module_prefix'] + 'Positive': b'CONTROL', driver.CONSUMER: b'CONSUMER'}
        def imports(text):
            if text == 'FIXTURE_A' and fixture_imports_candidate:
                return [candidates[0]]
            return list(candidates) if text == 'CONSUMER' else [prerequisite]
        def order(stage, roots):
            return [prerequisite, *candidates] if set(roots) & set(candidates) else [prerequisite]
        q = SimpleNamespace(PROJECT=('Zeta23.', 'Zeta23Arithmetic.'), imports=imports, project_order=order)
        donor = {'plan': {'project_modules': [prerequisite]}}
        return q, sources, donor

    def test_fixture_first_plan_builds_only_two_candidates(self):
        q, sources, donor = self.planning_inputs()
        plan = driver.build_plan(q, self.root, self.mapping, sources, donor)
        phases = plan['phases']
        self.assertEqual([x[2] for x in phases[:2]], plan['fixture_modules'])
        self.assertEqual([x[2] for x in phases[2:4]], self.mapping['candidate_modules'])
        self.assertEqual([x[2] for x in phases if x[1] == 'project'], self.mapping['candidate_modules'])

    def test_fixture_candidate_import_is_rejected(self):
        q, sources, donor = self.planning_inputs(True)
        with self.assertRaisesRegex(ValueError, 'literal fixture imports a candidate'):
            driver.build_plan(q, self.root, self.mapping, sources, donor)

    def test_unverified_dependency_is_rejected(self):
        q, sources, donor = self.planning_inputs()
        donor['plan']['project_modules'] = []
        with self.assertRaisesRegex(ValueError, 'unverified prerequisite'):
            driver.build_plan(q, self.root, self.mapping, sources, donor)

    def test_candidate_prebuilt_in_donor_is_rejected(self):
        q, sources, donor = self.planning_inputs()
        donor['plan']['project_modules'].append(self.mapping['candidate_modules'][0])
        with self.assertRaisesRegex(ValueError, 'already built by direct4'):
            driver.build_plan(q, self.root, self.mapping, sources, donor)

    def fixture_q(self, tree_result=None, tree_error=None):
        fixture = self.mapping['fixtures'][0]
        data = (REPO / fixture['path']).read_bytes()
        path = self.root / fixture['path']
        path.parent.mkdir(parents=True)
        path.write_bytes(data)
        def git(repo, *args):
            if args[0] == 'show':
                return data
            if args[0] == 'ls-tree':
                if tree_error is not None:
                    raise tree_error
                return tree_result
            return b''
        return SimpleNamespace(git=git, module_path=self.q.module_path)

    def test_candidate_at_fixture_freeze_is_rejected(self):
        q = self.fixture_q(tree_result=b'100644 blob candidate\tCandidate.lean\n')
        with self.assertRaisesRegex(ValueError, 'candidate already present'):
            driver.authenticate_fixtures(q, self.root, 'head', self.mapping)

    def test_git_error_does_not_count_as_candidate_absence(self):
        error = subprocess.CalledProcessError(128, ['git', 'ls-tree'])
        q = self.fixture_q(tree_error=error)
        with self.assertRaises(subprocess.CalledProcessError):
            driver.authenticate_fixtures(q, self.root, 'head', self.mapping)


if __name__ == '__main__':
    unittest.main(verbosity=2)
