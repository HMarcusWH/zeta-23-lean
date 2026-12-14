#!/usr/bin/env python3
"""Narrow diagnostic of existing S3 qualification policies, not Lean proof evidence.

Uses the unchanged Round 2 graph auditor and existing assembly Python controls.
The deliberately synthetic graphs below are never described as compiler exports.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/a579a155ea87')
REPO = ROOT / 'zeta-23-lean'
OUT = ROOT / 'agent-contracts'
BASE = '9f62bf89b4e86adcdfea155c2322859bed000bdd'
VERIFY = REPO / 'verification/step4-pr333'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def identity(rel):
    raw = subprocess.check_output(['git', '-C', str(REPO), 'show', BASE + ':' + rel])
    if raw != (REPO / rel).read_bytes():
        raise ValueError('audited source differs from immutable base: ' + rel)
    return {'path': rel, 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def main():
    OUT.mkdir(exist_ok=True)
    audited = ['verification/step4-pr333/r2-integration-20261210/qualify.py',
               'verification/step4-pr333/r2-integration-20261210/SUPPLEMENTAL_ROOTS.json',
               'verification/step4-pr333/qualify_assembly.py',
               'verification/step4-pr333/qualify_s3_source_joins.py',
               'verification/step4-pr333/s3_direct.py',
               'verification/step4-pr333/test_assembly.py',
               'verification/step4-pr333/integration-20261209/compare_compact.py']
    source_identities = [identity(p) for p in audited]
    qualify = load('r3_s3_existing_r2_qualify', VERIFY / 'r2-integration-20261210/qualify.py')
    registry = json.loads((VERIFY / 'r2-integration-20261210/SUPPLEMENTAL_ROOTS.json').read_text())
    rows = [r for r in registry['roots'] if r['scope'] == 's3-actual']
    roots = [(r['root'], r['module']) for r in rows]
    root_modules = dict(roots)
    forbidden_old = 'Data.finrank_rows_ne_zero'
    historical_origin = 'Zeta23Arithmetic.New.Filling.FillingTheorem'
    rank = 'Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_kernel_rank_bound'
    rank_origin = 'Zeta23Arithmetic.Research.Step4Compression.Continuation.M47FrameRank'
    allowed = {*root_modules.values(), historical_origin, rank_origin}

    def node(name, module, refs=()):
        return {'name': name, 'module': module, 'kind': 'THEOREM',
                'type_refs': [], 'value_refs': sorted(refs),
                'structural_refs': [], 'instance_refs': []}

    def graph(name, values):
        path = OUT / (name + '.synthetic.jsonl')
        values = [*values, {'schema': 'STEP4_DEPENDENCY_CLOSURE_V1',
                           'count': len(values), 'roots': [list(x) for x in roots]}]
        path.write_text(''.join(json.dumps(v, sort_keys=True) + '\n' for v in values))
        return path

    # This intentionally fabricated proof graph tests the checker policy alone.
    old_graph = graph('old-row-positive-policy', [
        node(roots[0][0], roots[0][1]),
        node(roots[1][0], roots[1][1], [forbidden_old]),
        node(forbidden_old, historical_origin)])
    raw = qualify.audit_graph(old_graph, roots, allowed, 's3-actual',
        registry['scopes']['s3-actual'].get('additional_dependency_policy'))
    if forbidden_old in raw['forbidden']:
        raise ValueError('diagnostic premise changed: original s3-actual policy now excludes old row proof')
    explicit_rejection = None
    try:
        qualify.audit_graph(old_graph, roots, allowed, 's3-actual',
            {'forbidden_exact_additions': [forbidden_old]})
    except ValueError as exc:
        explicit_rejection = str(exc)
    if explicit_rejection != 'duplicate/forbidden declaration: ' + forbidden_old:
        raise ValueError('explicit policy did not reach intended exclusion diagnostic')

    # A union-level required name can belong to the other root in a two-root scope.
    misplaced = graph('union-required-input-policy', [
        node(roots[0][0], roots[0][1], [rank]),
        node(roots[1][0], roots[1][1]),
        node(rank, rank_origin)])
    union_acceptance = qualify.audit_graph(misplaced, roots, allowed, 's3-actual',
        {'required_actual_inputs': [rank]})
    # Intermediate required names do not receive exact-origin checks in this auditor.
    wrong_origin = graph('intermediate-origin-policy', [
        node(roots[0][0], roots[0][1]),
        node(roots[1][0], roots[1][1], [rank]),
        node(rank, historical_origin)])
    origin_acceptance = qualify.audit_graph(wrong_origin, roots, allowed, 's3-actual',
        {'required_actual_inputs': [rank]})

    commands = []
    tests = [
        'test_assembly.AssemblyChecks.test_spectral_terminal_spread_cut_and_retained_short_boundary',
        'test_assembly.AssemblyChecks.test_spectral_terminal_cut_commands_cover_both_variants']
    for mode in ('normal', 'optimized'):
        argv = [sys.executable, '-B', *(['-O'] if mode == 'optimized' else []), '-m', 'unittest', *tests]
        started = time.monotonic()
        proc = subprocess.run(argv, cwd=VERIFY, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = OUT / ('assembly-spectral-' + mode + '.log')
        log.write_bytes(proc.stdout)
        command = {'argv': argv, 'cwd': str(VERIFY), 'exit_code': proc.returncode,
                   'seconds': time.monotonic() - started, 'log': log.name, 'log_sha256': sha(log)}
        commands.append(command)
        if proc.returncode != 0:
            raise RuntimeError('existing spectral controls failed: ' + mode)

    record = {
        'schema': 'R3_S3_EXISTING_POLICY_DIAGNOSTIC_V1',
        'base': BASE, 'source_identities': source_identities,
        'executed_kind': 'PYTHON_SOURCE_POLICY_CONTROLS_AND_SYNTHETIC_GRAPH_DIAGNOSTICS_ONLY',
        'synthetic_graphs_are_compiler_exports': False,
        'mathematical_proof_claim': False, 'proof_acceptance': False,
        'independent_supplier_admitted': False,
        'lean_compilation_executed_by_this_audit': False,
        'findings': {
            'registered_s3_actual_accepts_synthetic_old_row_dependency': True,
            'explicit_old_row_policy_reaches_intended_rejection': explicit_rejection,
            'union_required_input_can_be_reached_only_from_other_root': True,
            'required_intermediate_name_does_not_bind_its_origin': True,
            'required_root_origin_is_checked_by_original_auditor': True,
            's3_supplemental_repeat_requires_negative_exit_one': True,
            's3_supplemental_repeat_explicitly_leaves_binder_closure_alternate_unrun': True},
        'synthetic_diagnostics': {
            'old_row_graph': {'path': old_graph.name, 'sha256': sha(old_graph), 'accepted_result': raw},
            'union_graph': {'path': misplaced.name, 'sha256': sha(misplaced),
                            'accepted_result': union_acceptance},
            'origin_graph': {'path': wrong_origin.name, 'sha256': sha(wrong_origin),
                             'accepted_result': origin_acceptance}},
        'commands': commands,
        'minimal_required_supplement': 'On each actual root closure separately, apply the inherited strict forbidden set and require each named dependency to have the exact expected module origin. The proposed JSON records those pairs. No actual closure was exported here.'}
    save(OUT / 'existing_policy_diagnostics.json', record)
    print(json.dumps({'status': 'PASS_DIAGNOSTICS_ONLY',
                      'existing_tests': '2 normal + 2 optimized',
                      'synthetic_acceptances': 3, 'intended_explicit_rejections': 1,
                      'proof_acceptance': False}))


if __name__ == '__main__':
    main()
