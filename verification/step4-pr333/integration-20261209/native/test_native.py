"""Policy controls for the full native denominator and proof-evidence gates."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import sys
import os

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import scope
import qualify
from checks import (audit_graph, positive_reports, alternate_reports, negative_probes,
                    alternate_source, rigid, MARKER, negative_result)

REPO = HERE.parents[3]


class NativeControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows, cls.data = scope.load(REPO)

    def selection(self, registry=None, candidates=None, real=None):
        return scope.select(registry or self.data['CONTRACTS'], candidates or self.data['CANDIDATES'],
                            real or self.data['S504D_REAL_CONTRACT'])

    def test_denominator_and_successor(self):
        self.assertEqual(len(self.rows), 48)
        self.assertEqual(len({r['unit_id'] for r in self.rows}), 46)
        selected = [r for r in self.rows if r['unit_id'] == 'S5.04d::fixed-j-subpower']
        self.assertEqual(len(selected), 1)
        self.assertEqual(selected[0]['root'], self.data['S504D_REAL_CONTRACT']['root'])
        self.assertNotIn(self.data['S504D_REAL_CONTRACT']['legacy']['root'], [r['root'] for r in self.rows])

    def test_missing_unit_rejected(self):
        reg = deepcopy(self.data['CONTRACTS'])
        reg['units'] = [u for u in reg['units'] if u['unit_id'] != 'S5.00a']
        with self.assertRaisesRegex(ValueError, 'unit denominator'):
            self.selection(registry=reg)

    def test_missing_root_rejected(self):
        cand = deepcopy(self.data['CANDIDATES'])
        cand['units'] = [r for r in cand['units'] if r['root'] != self.rows[0]['root']]
        with self.assertRaisesRegex(ValueError, 'root denominator'):
            self.selection(candidates=cand)

    def test_duplicate_root_rejected(self):
        cand = deepcopy(self.data['CANDIDATES'])
        cand['units'].append(next(r for r in cand['units'] if r['unit_id'] == 'S5.00a'))
        with self.assertRaisesRegex(ValueError, 'root denominator'):
            self.selection(candidates=cand)

    def test_held_supplier_excluded(self):
        held = {u['unit_id'] for u in self.data['CONTRACTS']['units']
                if u['owner'] in scope.OWNERS and u['role'] in {'OPEN_SUPPLIER_TARGET','TERMINAL_VARIANT'}}
        self.assertTrue(held)
        self.assertTrue(held.isdisjoint({r['unit_id'] for r in self.rows}))
        reg = deepcopy(self.data['CONTRACTS'])
        next(u for u in reg['units'] if u['unit_id'] == 'S5.00a')['role'] = 'OPEN_SUPPLIER_TARGET'
        with self.assertRaisesRegex(ValueError, 'supplier/optional'):
            self.selection(registry=reg)

    def test_wrong_epoch_rejected(self):
        cand = deepcopy(self.data['CANDIDATES'])
        next(r for r in cand['units'] if r['unit_id'] == 'S5.00a')['epoch'] = 'compact'
        with self.assertRaisesRegex(ValueError, 'epoch routing'):
            self.selection(candidates=cand)

    def test_legacy_promotion_rejected(self):
        real = deepcopy(self.data['S504D_REAL_CONTRACT'])
        real['legacy']['status'] = 'PASS'
        with self.assertRaisesRegex(ValueError, 'historical disposition'):
            self.selection(real=real)

    def test_exact_checkout_bindings(self):
        for name, count in (("mandatory", 48), ("cofactor", 3), ("s1-generic", 1),
                            ("local-filters", 30), ("signed-comparison", 2), ("gevrey-strip", 11)):
            with self.subTest(scope=name):
                binding = qualify.bind_repo(REPO, name)
                self.assertEqual(binding["root_denominator"], count)
                self.assertFalse(binding["proof_acceptance"])
                self.assertEqual(binding["supplier_promotions"], 0)
                self.assertEqual(set(binding["fixtures"]), {r["expected_file"] for r in binding["rows"]})

    def test_recovered_fixture_requires_ancestry(self):
        real_git = qualify.git

        def missing_ancestor(repo, *args):
            if args[0] == "merge-base" and args[1] == scope.ARITHMETIC_AND_GEVREY_FREEZE:
                return b"0" * 40
            return real_git(repo, *args)

        with patch.object(qualify, "git", side_effect=missing_ancestor):
            with self.assertRaisesRegex(ValueError, "supplemental expectation or ancestry differs"):
                qualify.bind_repo(REPO, "gevrey-strip")

    def test_recovered_supplements(self):
        counts = {"local-filters": (30, 9), "signed-comparison": (2, 1), "gevrey-strip": (11, 2)}
        self.assertEqual(set(counts), set(scope.RECOVERED_ROOTS))
        seen = {r["root"] for r in self.rows}
        for route, (n, modules) in counts.items():
            rows, _ = qualify.rows_for(REPO, route)
            self.assertEqual(len(rows), n)
            self.assertEqual(len({r["file"] for r in rows}), modules)
            for r in rows:
                self.assertNotIn(r["root"], seen)
                seen.add(r["root"])
                self.assertIsNone(r["unit_id"])
                self.assertIs(r["proof_authority"], False)
                self.assertEqual(r["role"], "CONDITIONAL_PROOF" if route == "signed-comparison"
                                 else "SUPPLEMENTAL_SUPPORT")
                name = r["root"].rsplit(".", 1)[-1]
                target = r["expected_file"]
                self.assertEqual(r["expected"], target + "." + name)
                raw = (HERE / (target + ".lean")).read_bytes()
                self.assertEqual(scope.blob(raw), scope.RECOVERED_FIXTURES[target][1])
                self.assertNotIn(b"import Zeta23.Step4Compression.Native.", raw.replace(
                    b"import Zeta23.Step4Compression.Native.RoughSurvivor.MaskDefinitions", b""))
                self.assertIn("def " + name + " : Prop", raw.decode())
                self.assertIn("theorem " + name, (REPO / r["file"]).read_text())

    def test_signed_comparison_remains_conditional(self):
        raw = (HERE / "SignedComparisonExpected.lean").read_text()
        self.assertEqual(raw.count("Tendsto ("), 2)
        self.assertEqual(raw.count("∀ R : ℝ, ∃ T"), 2)
        self.assertEqual(raw.count("- (E T : ℝ) ≤ 0"), 2)

    def test_scoped_supplement(self):
        rows = scope.supplemental()
        self.assertEqual(len(rows), 3)
        self.assertTrue(all(r['unit_id'] is None for r in rows))
        fixture = (REPO / scope.SUPPLEMENTAL_FIXTURE).read_text()
        for r in rows:
            self.assertIn('def ' + r['expected'].split('.')[-1] + ' : Prop', fixture)

    def test_s1_host_scope_keeps_native_denominator_separate(self):
        rows = scope.s1_generic(self.data)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]['unit_id'], 'S1.03')
        self.assertEqual(rows[0]['expected_file'], 'GenericExpected')
        self.assertNotIn(rows[0]['root'], {r['root'] for r in self.rows})
        self.assertEqual(len(self.rows), 48)
        changed = deepcopy(self.data)
        next(r for r in changed['CANDIDATES']['units'] if r['unit_id'] == 'S1.03')['epoch'] = 'compact'
        with self.assertRaisesRegex(ValueError, 'routing'):
            scope.s1_generic(changed)

    def test_inherited_lean_path_rejected_before_stage_use(self):
        with patch.dict(os.environ, {'LEAN_PATH': '/untrusted/prebuilt'}):
            with self.assertRaisesRegex(ValueError, 'inherited LEAN_PATH'):
                qualify.Execution(Path('/missing'), Path('/missing'), Path('/missing'), 'mandatory')

    def test_fresh_build_rejects_private_objects_and_symlink(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'build'
            path.mkdir()
            (path / 'Old.olean.private').write_bytes(b'stale')
            with self.assertRaisesRegex(ValueError, 'inherited Lean objects'):
                qualify.require_fresh_build(path, 'test')
            link = Path(d) / 'link'
            link.symlink_to(path, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, 'symlink'):
                qualify.require_fresh_build(link, 'test')

    def dependency_artifacts(self, directory):
        objects = {'mathlib/.lake/build/lib/lean/Mathlib.olean': 'a' * 64}
        packages = {'mathlib': {'revision': qualify.HOST_MATHLIB, 'tree': 'b' * 40, 'path': '/private/mathlib'}}
        qualify.write(directory / 'dependency-objects.json', objects)
        qualify.write(directory / 'dependency-before-build.json',
                      {'schema':'PR333_NATIVE_CLEAN_DEPENDENCY_INPUTS_V1', 'packages':packages,
                       'inherited_object_count':0})
        return {'package_object_inventory_sha256':qualify.digest(directory / 'dependency-objects.json'),
                'package_object_count':1, 'packages':packages,
                'object_provenance':'BUILT_FROM_CLEAN_PINNED_SOURCES',
                'before_build_sha256':qualify.digest(directory / 'dependency-before-build.json'),
                'runtime_authentication':'PINNED_VERSION_AND_EXECUTABLE_HASH_ONLY'}

    def test_clean_dependency_build_requires_actual_successful_command(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            environment = self.dependency_artifacts(path)
            good = {'command':['lake','build','Mathlib'], 'exit_code':0}
            qualify.verify_dependency_artifacts(path, environment, [good])
            for bad in ([], [dict(good, exit_code=1)], [good,good],
                        [{'command':['lake','exe','cache','get'], 'exit_code':0}]):
                with self.assertRaisesRegex(ValueError, 'required command'):
                    qualify.verify_dependency_artifacts(path, environment, bad)

    def test_dependency_inventory_and_clean_input_tampering_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            good = [{'command':['lake','build','Mathlib'], 'exit_code':0}]
            environment = self.dependency_artifacts(path)
            (path / 'dependency-objects.json').write_text('{}')
            with self.assertRaisesRegex(ValueError, 'artifact changed'):
                qualify.verify_dependency_artifacts(path, environment, good)
            environment = self.dependency_artifacts(path)
            before = json.loads((path / 'dependency-before-build.json').read_text())
            before['inherited_object_count'] = 1
            qualify.write(path / 'dependency-before-build.json', before)
            environment['before_build_sha256'] = qualify.digest(path / 'dependency-before-build.json')
            with self.assertRaisesRegex(ValueError, 'recorded clean sources'):
                qualify.verify_dependency_artifacts(path, environment, good)

    def test_independent_dependency_executions_bind_real_host_identity(self):
        first = {"execution_context": {
            "host_schema": "PR333_EXECUTION_HOST_V1", "hostname": "reused-vm-image",
            "kernel_boot_id": "11111111-1111-4111-8111-111111111111"},
            "packages": {"mathlib": {"path": "/private/stage/.lake/packages/mathlib"}}}
        second = deepcopy(first)
        with self.assertRaisesRegex(ValueError, "same host and paths"):
            qualify.require_independent_dependency_executions(first, second)
        second["execution_context"].update(runner_name="another", job="b", run_id="2")
        with self.assertRaisesRegex(ValueError, "same host and paths"):
            qualify.require_independent_dependency_executions(first, second)
        second["execution_context"]["kernel_boot_id"] = "22222222-2222-4222-8222-222222222222"
        qualify.require_independent_dependency_executions(first, second)
        second = deepcopy(first)
        second["packages"]["mathlib"]["path"] = "/private/another/.lake/packages/mathlib"
        qualify.require_independent_dependency_executions(first, second)
        second["packages"] = {}
        with self.assertRaisesRegex(ValueError, "package identities"):
            qualify.require_independent_dependency_executions(first, second)

    def reports(self):
        return '\n'.join(MARKER + '\nNATIVE_BINDER_PASS ' + r['root'] + ' 2\n' +
                         "'" + r['root'] + "' does not depend on any axioms" for r in self.rows) + '\n'

    def test_report_exact_population(self):
        self.assertEqual(len(positive_reports(self.reports(), self.rows)['roots']), 48)

    def test_report_missing_duplicate_and_wrong_root(self):
        good = self.reports()
        root = self.rows[0]['root']
        for bad in (good.replace('NATIVE_BINDER_PASS ' + root, 'NATIVE_BINDER_PASS Wrong.root', 1),
                    good + 'NATIVE_BINDER_PASS ' + root + ' 2\n',
                    good.replace(MARKER, '', 1)):
            with self.assertRaises(ValueError):
                positive_reports(bad, self.rows)

    def test_forbidden_axiom_report(self):
        text = self.reports().replace('does not depend on any axioms', 'depends on axioms: [sorryAx]', 1)
        with self.assertRaisesRegex(ValueError, 'axiom'):
            positive_reports(text, self.rows)

    def test_alternate_population_and_controls(self):
        text = '\n'.join('NATIVE_ALTERNATE_PASS ' + r['root'] + ' 100' for r in self.rows)
        text += '\nNATIVE_VALID_EXPORT_PASS 3\nNATIVE_INVALID_EXPORT_REJECTED\n'
        self.assertEqual(len(alternate_reports(text, self.rows)), 48)
        for bad in (text.replace('NATIVE_INVALID_EXPORT_REJECTED', ''),
                    text.replace('NATIVE_VALID_EXPORT_PASS 3', ''),
                    text + 'NATIVE_ALTERNATE_PASS ' + self.rows[0]['root'] + ' 100\n',
                    text.replace(self.rows[0]['root'], 'Wrong.root', 1)):
            with self.assertRaises(ValueError):
                alternate_reports(bad, self.rows)

    def test_alternate_serializes_every_root(self):
        source = alternate_source(self.rows)
        for r in self.rows:
            self.assertEqual(source.count('`' + r['root'] + ')'), 1)
        self.assertIn('replayFromFresh', source)
        self.assertIn('type := mkConst ``False, value := mkConst ``True.intro', source)

    def test_controls_require_specific_comparator_failures(self):
        probes = negative_probes()
        self.assertEqual(len(probes), 5)
        self.assertEqual(sum(failure is None for _, _, failure in probes), 1)
        self.assertTrue(any(failure == 'NATIVE_BINDER_MISMATCH' for _, _, failure in probes))
        self.assertIn('nativeCompareBinders', rigid('Probe.root', 'Probe.Expected'))

    def test_negative_rejection_cannot_be_missing_import_or_crash(self):
        marker = 'NATIVE_BINDER_MISMATCH'
        negative_result(1, marker, marker)
        for code, text in ((0, marker), (137, marker), (124, marker), (1, ''),
                           (1, marker + '\nunknown module prefix'),
                           (1, marker + '\nNATIVE_BINDER_PASS Wrong.root 2'), (1, marker * 2)):
            with self.assertRaises(ValueError):
                negative_result(code, text, marker)

    def graph(self):
        root = 'Zeta23.Step4Compression.Native.S5.Test.root'
        mod = 'Zeta23.Step4Compression.Native.S5.Test'
        rows = [{'root': root, 'file': mod.replace('.', '/') + '.lean'}]
        nodes = [dict(name=root, module=mod, kind='THEOREM', type_refs=['True'], value_refs=['True.intro'],
                      structural_refs=[], instance_refs=[]),
                 dict(name='True', module='Init.Prelude', kind='INDUCTIVE', type_refs=[], value_refs=[],
                      structural_refs=['True.intro'], instance_refs=[]),
                 dict(name='True.intro', module='Init.Prelude', kind='CONSTRUCTOR', type_refs=['True'],
                      value_refs=[], structural_refs=['True'], instance_refs=[])]
        return root, mod, rows, nodes

    def audit(self, nodes, rows):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'graph.jsonl'
            trailer = {'schema': 'STEP4_DEPENDENCY_CLOSURE_V1', 'count': len(nodes),
                       'roots': [[r['root'], r['file'].removesuffix('.lean').replace('/', '.')] for r in rows]}
            path.write_text(''.join(json.dumps(n) + '\n' for n in nodes + [trailer]))
            return audit_graph(path, rows)

    def test_graph_positive_and_all_channels(self):
        _, _, rows, nodes = self.graph()
        result = self.audit(nodes, rows)
        self.assertEqual(result['declarations'], 3)
        self.assertEqual(set(result['edges']), {'type_refs','value_refs','structural_refs','instance_refs'})

    def test_graph_mutations_fail_closed(self):
        _, _, rows, nodes = self.graph()
        mutations = []
        missing = deepcopy(nodes); missing[0]['value_refs'] = ['Missing.root']; mutations.append(missing)
        wrong = deepcopy(nodes); wrong[0]['module'] = 'Zeta23Arithmetic.Unpaid'; mutations.append(wrong)
        axiom = deepcopy(nodes); axiom[2]['kind'] = 'AXIOM'; mutations.append(axiom)
        instance = deepcopy(nodes); instance[0]['instance_refs'] = ['Unseen.instance']; mutations.append(instance)
        structural = deepcopy(nodes); structural[0]['structural_refs'] = ['Unseen.rec']; mutations.append(structural)
        duplicate = deepcopy(nodes); duplicate.append(duplicate[-1]); mutations.append(duplicate)
        unsorted = deepcopy(nodes); unsorted[0]['type_refs'] = ['True', 'True']; mutations.append(unsorted)
        extra = deepcopy(nodes); extra.append(dict(name='Unused', module='Init.Core', kind='DEFINITION',
                                                  type_refs=[],value_refs=[],structural_refs=[],instance_refs=[])); mutations.append(extra)
        for bad in mutations:
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    self.audit(bad, rows)


if __name__ == '__main__':
    unittest.main()
