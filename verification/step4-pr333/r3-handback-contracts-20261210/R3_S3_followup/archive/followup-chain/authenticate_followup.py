#!/usr/bin/env python3
"""Read-only source/provenance carry-forward; never invokes Lean or Lake.

This is a narrow source audit, not a full compact-stage reconstruction receipt.
Borrowed caches and the checkout are read only.  Output stays in this lane.
"""
import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess
from datetime import datetime, timezone

REPO = Path('/workspace/scratch/a579a155ea87/zeta-23-lean')
OUT = Path('/workspace/scratch/a579a155ea87/followup-chain')
BASE = '9f62bf89b4e86adcdfea155c2322859bed000bdd'
HEAD = 'bdb69528d24bf5cb33fa80911ad9d5474b5c0c24'
FREEZE = '2a2fefd7b0aa678ae66842423dddef92f5ccf104'
PRIOR = Path('/workspace/scratch/a579a155ea87/agent-blocks/narrow_cones.json')

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args])

def content(ref, path):
    return git('show', ref + ':' + path)

def identity(ref, path):
    b = content(ref, path)
    return {'path': path, 'source_commit': ref, 'bytes': len(b),
            'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'sha256': sha(b)}

def tree(ref):
    result = {}
    for row in git('ls-tree', '-r', '-z', ref).split(b'\0'):
        if not row:
            continue
        meta, name = row.split(b'\t', 1)
        mode, kind, oid = meta.decode().split()
        if kind == 'blob':
            result[name.decode()] = oid
    return result

raw_prior = PRIOR.read_bytes()
require(sha(raw_prior) == 'f4dbb0cfcfe25162ac240dd979a3b4dc0c7eb678fa5027884fab3dc8f85b06aa',
        'prior narrow projection changed')
prior = json.loads(raw_prior)
t_base, t_head = tree(BASE), tree(HEAD)
parser_path = prior['parser']['path']
require(t_base[parser_path] == t_head[parser_path] == prior['parser']['git_blob'],
        'source import parser changed')
parser = next(n for n in ast.parse(content(BASE, parser_path)).body
              if isinstance(n, ast.FunctionDef) and n.name == 'source_imports')
ns = {'require': require, 're': re}
exec(compile(ast.Module(body=[parser], type_ignores=[]), parser_path, 'exec'), ns)
imports = ns['source_imports']

lean_delta = []
for path in sorted(set(t_base) | set(t_head)):
    if path.endswith('.lean') and t_base.get(path) != t_head.get(path):
        change = 'A' if path not in t_base else 'D' if path not in t_head else 'M'
        record = {'change': change, 'path': path, 'before_blob': t_base.get(path),
                  'after_blob': t_head.get(path)}
        if change == 'M':
            old, new = content(BASE, path), content(HEAD, path)
            record.update({'before_sha256': sha(old), 'after_sha256': sha(new),
                           'imports_unchanged': imports(old.decode()) == imports(new.decode()),
                           'imports': imports(new.decode())})
        lean_delta.append(record)

carry = {}
for name, cone in prior['cones_from_effective_compact_source_lookup'].items():
    touched = []
    for i in cone['file_inventory_ids']:
        r = prior['shared_source_inventory'][i]
        # Current Step4 is overlaid on immutable compact staging sources.
        if r['origin'] == 'ASSIGNED_STEP4_OVERLAY':
            require(t_base[r['path']] == r['git_blob'], 'base overlay identity drift')
            require(r['path'] in t_head, 'removed projected module')
            if t_head[r['path']] != r['git_blob']:
                old, new = content(BASE, r['path']), content(HEAD, r['path'])
                require(imports(old.decode()) == imports(new.decode()), 'changed import graph')
                touched.append({'path': r['path'], 'old_git_blob': r['git_blob'],
                                **identity(HEAD, r['path'])})
    carry[name] = {k: cone[k] for k in ('roots', 'project_module_count', 'counts',
                                      'import_edge_count_including_external', 'missing_project_modules')}
    carry[name]['changed_sources_with_identical_imports'] = touched
    carry[name]['provenance_status'] = 'SOURCE_GRAPH_CARRIED_FORWARD_FROM_AUTHENTICATED_NARROW_PROJECTION'

P = 'Zeta23Arithmetic/Research/Step4Compression/'
critical = [
    'S3/IndependentSupplier.lean', 'S3/Targets.lean', 'S3/DirectFamilyTarget.lean',
    'S3/Terminal.lean', 'S3/SourceMatch.lean', 'S3/ComparisonFormsOfRowPos.lean',
    'S3/LongFormsOfRowPos.lean', 'Continuation/M43ActualBlocks.lean',
    'Continuation/M43IsotypicJoin.lean', 'Continuation/M47FrameRank.lean',
    'Continuation/M47ActualRowRank.lean', 'Continuation/M47DirectEnough.lean',
    'Continuation/M47TraceRank.lean', 'Continuation/M42ActualTrace.lean',
    'Continuation/M42FillingTrace.lean', 'Continuation/M23ActualRankReceiver.lean',
    'Continuation/M48RetainedShort.lean', 'Continuation/M48ShortWitnessData.lean',
    'Continuation/M48ShortWitness.lean', 'Common/EndgameDefinitions.lean',
    'Common/EndgameReceivers.lean', 'Continuation/M47ActualMapRank.lean']
critical_paths = [P + x for x in critical] + [
    'Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean',
    'Zeta23/Step4Compression/Weighted/CompleteWindow.lean',
    'verification/step4-pr333/s3_direct.py', 'verification/step4-pr333/qualify_assembly.py']
fixture_rows = {}
for name, row in prior['fixtures'].items():
    now = identity(HEAD, row['path'])
    require(now['git_blob'] == row['git_blob'], 'fixture changed')
    fixture_rows[name] = {**now, 'generated_alias': row['generated_alias'],
                         'unchanged_from_original_assigned_base': True}
orig_path = fixture_rows['original_direct_fixture']['path']
require(content(FREEZE, orig_path) == content(HEAD, orig_path), 'original fixture freeze changed')
fixture_rows['original_direct_fixture']['frozen_commit'] = FREEZE
fixture_rows['original_direct_fixture']['candidate_modules_absent_at_freeze'] = {
    p: p not in tree(FREEZE) for p in (P+'S3/IndependentSupplier.lean', P+'S3/Terminal.lean')}

metadata = []
for p in [
    '/workspace/scratch/66d7253e91a0/minimal-stage/.lake/packages/mathlib',
    '/workspace/scratch/ea6e8b13419d/mathlib', '/tmp/r3-gwin-deps',
    '/workspace/scratch/bbe00478735e/runtime/object-store',
    '/home/agent/r2-gwin-work/mathlib', '/home/agent/r3-s3-work/deps',
    '/home/agent/r3-s3-work/active']:
    q = Path(p)
    item = {'path': p, 'exists': q.exists(), 'resolved': str(q.resolve())}
    if q.exists():
        proc = subprocess.run(['git', '-C', p, 'rev-parse', 'HEAD'], capture_output=True, text=True)
        item['source_git_head'] = proc.stdout.strip() if proc.returncode == 0 else None
        f, tc = q/'Mathlib.lean', q/'lean-toolchain'
        item.update({'Mathlib_source_sha256': sha(f.read_bytes()) if f.exists() else None,
                     'lean_toolchain': tc.read_text().strip() if tc.exists() else None,
                     'Mathlib_olean_present': any((q/r).exists() for r in
                                                 ('Mathlib.olean', '.lake/build/lib/lean/Mathlib.olean'))})
    metadata.append(item)

result = {
    'schema': 'R3_S3_FOLLOWUP_SOURCE_REVIEW_V1',
    'status': 'SOURCE_REVIEW_ONLY_NO_PROOF_QUALIFICATION',
    'observed_at_utc': datetime.now(timezone.utc).isoformat(),
    'base_commit': BASE, 'reviewed_commit': HEAD,
    'reviewed_tree': git('rev-parse', HEAD+'^{tree}').decode().strip(),
    'prior_narrow_projection': {'path': str(PRIOR), 'sha256': sha(raw_prior)},
    'source_delta': lean_delta,
    'effective_compact_cone_carry_forward': carry,
    'fixtures': fixture_rows,
    'critical_source_identities': [identity(HEAD, p) for p in critical_paths],
    'dependency_source_metadata': metadata,
    'first_actual_dependency_barrier': prior['first_actual_dependency_barrier']['source'],
    'builds_run': False, 'borrowed_paths_changed': False,
    'full_historical_stage_reconstructed': False,
    'limitations': [
        'Counts are source-import cones, not elaborated declaration closures.',
        'Fixture files themselves are excluded from project prerequisite counts.',
        'Compact native overlays retain their original immutable provenance; no full-stage PASS is asserted.',
        'Object inventory/presence does not prove compiler compatibility or cache provenance.',
        'The new ActualMapRank theorem is outside the four-root chain import graph.',
        'A complete alternate-checker, receiving-term, binder and per-root closure run remains necessary.'
    ]
}
dest = OUT/'source_identity.json'
dest.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
print(json.dumps({'output': str(dest), 'sha256': sha(dest.read_bytes()),
                  'source_delta': lean_delta,
                  'cone_counts': {k:v['project_module_count'] for k,v in carry.items()}}, indent=2))
