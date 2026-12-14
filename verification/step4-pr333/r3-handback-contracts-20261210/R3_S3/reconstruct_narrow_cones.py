#!/usr/bin/env python3
"""SOURCE-ONLY import projections; no Lean, Lake, worktrees, downloads or receipts.

This program reads immutable Git blobs in memory and writes only this lane's
JSON report. It does not claim to run any historical full-stage validation.
"""
import ast
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import subprocess

REPO = Path('/workspace/scratch/a579a155ea87/zeta-23-lean')
OUT = Path('/workspace/scratch/a579a155ea87/agent-blocks/narrow_cones.json')
BASE = '9f62bf89b4e86adcdfea155c2322859bed000bdd'
TREE = '5065d9c3573765299fa37fc03ae72edc8f6b9a4d'
OLD = '89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4'
LIVE = '832323de1f765f7a8f703ef5ff3e74a9a7a162e9'
R7 = '7b2414b97cbfefabf15e23707d31b02708c59284'
STRICT = '75c200a9c90f96c5b67e468afd1d8a3afeda4188'
COMPACT = '699ae49d3838f555eeb4f687d1e083fa3cd5208c'
PARENT = '4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af'
R23 = '994a89572452c01085e1528adc279c7cc4c514e1'
PRIOR = Path('/workspace/scratch/66d7253e91a0/R2_S3_rowpos_source_projection_manifest_2026-12-09.json')
PROJECT = ('Zeta23.', 'Zeta23Arithmetic.', 'Zeta23WindowArithmetic.')
STEP4 = ('Zeta23/Step4Compression/', 'Zeta23Arithmetic/Research/Step4Compression/')
PREFIX = 'Zeta23Arithmetic.Research.Step4Compression.'

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args])

require(git('rev-parse', BASE + '^{tree}').decode().strip() == TREE, 'assigned tree differs')
trees = {}
def tree(ref):
    if ref not in trees:
        rows = {}
        for line in git('ls-tree', '-r', '-z', ref).split(b'\0'):
            if not line:
                continue
            meta, path = line.split(b'\t', 1)
            mode, kind, oid = meta.decode().split()
            if kind == 'blob':
                rows[path.decode()] = oid
        trees[ref] = rows
    return trees[ref]

batch = subprocess.Popen(['git', '-C', str(REPO), 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
cache = {}
def raw_oid(oid):
    if oid not in cache:
        batch.stdin.write(oid.encode() + b'\n')
        batch.stdin.flush()
        header = batch.stdout.readline().decode().strip().split()
        require(len(header) == 3 and header[1] == 'blob', 'missing immutable blob: ' + oid)
        raw = batch.stdout.read(int(header[2]))
        require(batch.stdout.read(1) == b'\n', 'Git batch framing')
        require(blob(raw) == oid, 'recomputed Git blob mismatch: ' + oid)
        cache[oid] = raw
    return cache[oid]

def raw(ref, path):
    require(path in tree(ref), 'immutable source absent: ' + ref + ':' + path)
    return raw_oid(tree(ref)[path])

def identity(ref, path):
    b = raw(ref, path)
    return {'path': path, 'source_commit': ref, 'git_blob': blob(b), 'sha256': sha(b), 'bytes': len(b)}

def literal(ref, path, name):
    for node in ast.parse(raw(ref, path)).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return ast.literal_eval(node.value)
    raise ValueError('literal constant absent: ' + path + ':' + name)

# Execute only the immutable current qualifier's pure lexical import parser.
parser_path = 'verification/step4-pr333/r2-integration-20261210/generate_probes.py'
parser_ast = ast.parse(raw(BASE, parser_path))
parser = next(n for n in parser_ast.body if isinstance(n, ast.FunctionDef) and n.name == 'source_imports')
ns = {'require': require, 're': re}
exec(compile(ast.Module(body=[parser], type_ignores=[]), parser_path, 'exec'), ns)
imports = lru_cache(maxsize=None)(ns['source_imports'])

prior_raw = PRIOR.read_bytes()
require(sha(prior_raw) == 'aae0385fb16b1d8db89f5c37c682b25cbc8c4d5b9eee6db16839503c1c29a3da', 'prior source projection differs')
prior = json.loads(prior_raw)
port_path = 'verification/opica-native-terminal/PORT_MANIFEST.json'
lock_path = 'verification/opica-native-terminal/SOURCE_TREE_LOCK.json'
port = json.loads(raw(BASE, port_path))
lock = json.loads(raw(BASE, lock_path))
require(tree(BASE)[port_path] == tree(R7)[port_path] == '7ca689b1ce9b63df5b9256e1d47e426c05429a41', 'port manifest drift')
require(tree(BASE)[lock_path] == '4138d620093dd2a497c547d46caa97eed01a043d', 'source lock drift')
port_rows = {r['destination']: r for r in port['modules']}
lock_rows = {r['path']: r for r in lock['blobs']}
NOTICE = literal(BASE, 'verification/opica-native-terminal/port.py', 'NOTICE')
REV = re.compile(r'(?m)^import Zeta23Arithmetic\.((?:Lib|New)\.[A-Za-z0-9_.]+)(?=\s|$)')
retained_auth = {}
def authenticate_retained(path, b):
    if path in retained_auth:
        require(retained_auth[path]['git_blob'] == blob(b), 'retained multiple source versions')
        return
    r = port_rows[path]
    require(sha(b) == r['port_sha256'], 'ported source drift: ' + path)
    s = b.decode()
    require(s.startswith(NOTICE), 'missing retained attribution: ' + path)
    inverse = REV.sub(lambda m: 'import ' + m.group(1), s[len(NOTICE):]).encode()
    require(sha(inverse) == r['original_or_cut_sha256'], 'inverse port SHA mismatch: ' + path)
    original = lock_rows[r['original_path']]
    require(original['sha'] == r['original_git_blob'], 'supplier lock mismatch: ' + path)
    if r['module'] == 'New.ArithmeticOnly':
        require(sha(inverse) == 'c433d27ea109809ed7be4e75513714d3edc18bad9f0a578435644742aba5152e', 'frozen arithmetic endpoint cut differs')
        inverse_kind = 'FROZEN_ARITHMETIC_CUT; source-lock blob identifies original Main'
    else:
        require(blob(inverse) == original['sha'] and len(inverse) == original['size'], 'retained proof body altered: ' + path)
        inverse_kind = 'EXACT_ORIGINAL_SOURCE_BLOB_AND_SIZE'
    retained_auth[path] = {'git_blob': blob(b), 'port_sha256': sha(b), 'original_git_blob': r['original_git_blob'], 'original_or_cut_sha256': sha(inverse), 'inverse_kind': inverse_kind, 'bytes': len(b)}

# Authenticate the complete old limited inventory, not merely its file label.
for row in prior['files']:
    p = row['path']
    require(tree(BASE)[p] == tree(OLD)[p] == row['baseline_blob'], 'old retained projection no longer identical: ' + p)
    authenticate_retained(p, raw(BASE, p))
    require(retained_auth[p]['port_sha256'] == row['port_sha256'], 'old retained SHA differs')

fixtures = {
    'row_positive_fixture': ('verification/step4-pr333/r2-s3-20261209/expected/RowPositiveExpected.lean', 'R2Expected.F006'),
    'strong_blocks_fixture': ('verification/step4-pr333/r2-s3-20261209/expected/StrongPhysicalBlocksExpected.lean', 'R2Expected.F007'),
    'original_direct_fixture': ('verification/step4-pr333/expected/S3DirectCompletionExpected.lean', 'Step4PR333Expected.S3DirectCompletionExpected'),
}
roots = {key: [m for m in imports(raw(BASE, p).decode()) if m.startswith(PROJECT)] for key, (p, alias) in fixtures.items()}
roots.update({
    's3_actual_fixture_union': sorted(set(roots['row_positive_fixture'] + roots['strong_blocks_fixture'])),
    'actual_row_candidate': [PREFIX + 'Continuation.M47ActualRowRank'],
    'actual_strong_candidate': [PREFIX + 'Continuation.M43ActualBlocks'],
    's3_actual_candidate_and_fixture_union': [PREFIX + 'Continuation.M43ActualBlocks', PREFIX + 'Continuation.M47ActualRowRank', *roots['row_positive_fixture'], *roots['strong_blocks_fixture']],
    'original_direct_candidate_and_fixture_union': [PREFIX + 'S3.Terminal', *roots['original_direct_fixture']],
})

source_records = {}
def assigned_source(module):
    p = module.replace('.', '/') + '.lean'
    if p not in tree(BASE):
        return None
    return raw(BASE, p), {'source_commit': BASE, 'source_path': p, 'origin': 'ASSIGNED_COMMIT'}

def project(starts, resolver):
    done, active, order, missing = set(), set(), [], []
    graph, edges, external, records, umbrella = {}, [], set(), {}, []
    def visit(m):
        if not m.startswith(PROJECT):
            external.add(m)
            return
        if m in done:
            return
        require(m not in active, 'source import cycle: ' + m)
        active.add(m)
        found = resolver(m)
        if found is None:
            missing.append(m)
            active.remove(m)
            done.add(m)
            return
        b, origin = found
        p = m.replace('.', '/') + '.lean'
        if p in port_rows:
            authenticate_retained(p, b)
        imp = imports(b.decode())
        record = {'module': m, 'path': p, 'git_blob': blob(b), 'sha256': sha(b), 'bytes': len(b), **origin}
        records[m] = record
        graph[m] = imp
        for d in imp:
            edges.append([m, d])
            visit(d)
        if 'Mathlib' in imp:
            umbrella.append({**record, 'lines': [i for i, line in enumerate(b.decode().splitlines(), 1) if re.fullmatch(r'\s*import\s+Mathlib\s*', line)]})
        active.remove(m)
        done.add(m)
        order.append(m)
    for m in sorted(set(starts)):
        visit(m)
    counts = Counter('retained_Lib' if m.startswith('Zeta23Arithmetic.Lib.') else 'retained_New' if m.startswith('Zeta23Arithmetic.New.') else 'arithmetic_research' if m.startswith('Zeta23Arithmetic.Research.') else 'arithmetic_adapter' if m.startswith('Zeta23Arithmetic.') else 'native_Zeta23' if m.startswith('Zeta23.') else 'other' for m in order)
    return {'roots': sorted(set(starts)), 'project_module_count': len(order), 'counts': dict(counts), 'import_edge_count_including_external': len(edges), 'external_imports': sorted(external), 'missing_project_modules': missing, 'topological_project_order': order, 'whole_mathlib_importers': umbrella, 'files': [records[m] for m in sorted(records)], 'graph': graph}

cones = {key: project(start, assigned_source) for key, start in roots.items()}
require(cones['actual_row_candidate']['project_module_count'] == 709, 'historical actual row cone count changed')
require(set(m for m in cones['actual_row_candidate']['topological_project_order'] if m.startswith(('Zeta23Arithmetic.Lib.', 'Zeta23Arithmetic.New.'))) == {r['module'] for r in prior['files']}, 'historical retained row cone changed')

# Reconstruct only source lookup, in memory, following the unchanged compact
# staging recipe. We deliberately do not invoke epoch.stage, verify_files,
# prepare_successor or synthesize any full-stage receipt.
effective = {p: (oid, {'source_commit': R7, 'source_path': p, 'origin': 'R7_ARCHIVED_SOURCE'}) for p, oid in tree(R7).items() if p.endswith('.lean') and p.startswith(('Zeta23/', 'Zeta23Arithmetic/'))}
overlay_steps = []
def stage_raw(path):
    return raw_oid(effective[path][0])

def install(stage_path, ref, origin_path, label):
    effective[stage_path] = (tree(ref)[origin_path], {'source_commit': ref, 'source_path': origin_path, 'origin': label})

r7_overlay_path = 'verification/opica-native-terminal/compatibility/lean-4.35.0/OVERLAY_MANIFEST.json'
r7_rows = json.loads(raw(R7, r7_overlay_path))['replacements']
for row in r7_rows:
    p = row['destination']
    require(effective[p][0] == row['historical_git_blob'], 'R7 overlay preimage differs: ' + p)
    require(tree(R7)[row['replacement_path']] == row['replacement_git_blob'], 'R7 overlay replacement differs: ' + p)
    install(p, R7, row['replacement_path'], 'R7_COMPATIBILITY_OVERLAY')
overlay_steps.append({'label': 'R7_20_replacements', 'policy': identity(R7, r7_overlay_path), 'paths': [r['destination'] for r in r7_rows]})

strict_path = 'verification/opica-strict-step4/SOURCE_POLICY.json'
strict_policy = json.loads(raw(STRICT, strict_path))
for row in strict_policy['modules']:
    p = row['path']
    require(p not in effective, 'strict addition overwrites inherited source: ' + p)
    require(blob(raw(STRICT, p)) == row['git_blob'] and sha(raw(STRICT, p)) == row['sha256'], 'strict source identity differs: ' + p)
    install(p, STRICT, p, 'STRICT_SOURCE_ADDITION')
for p, row in strict_policy['overlays'].items():
    require(blob(stage_raw(p)) == row['original_git_blob'] and sha(stage_raw(p)) == row['original_sha256'], 'strict overlay preimage differs: ' + p)
    require(blob(raw(STRICT, row['path'])) == row['git_blob'] and sha(raw(STRICT, row['path'])) == row['sha256'], 'strict overlay output differs: ' + p)
    install(p, STRICT, row['path'], 'STRICT_COMPATIBILITY_OVERLAY')
overlay_steps.append({'label': 'STRICT_53_additions_2_replacements', 'policy': identity(STRICT, strict_path), 'paths': [r['path'] for r in strict_policy['modules']] + list(strict_policy['overlays'])})

compact_path = 'verification/compact-window/SOURCE_POLICY.json'
compact_policy = json.loads(raw(COMPACT, compact_path))
for row in compact_policy['modules']:
    p = row['path']
    require(p not in effective, 'compact addition overwrites inherited source: ' + p)
    require(blob(raw(COMPACT, p)) == row['git_blob'] and sha(raw(COMPACT, p)) == row['sha256'], 'compact addition differs: ' + p)
    install(p, COMPACT, p, 'COMPACT_SOURCE_ADDITION')
overlay_steps.append({'label': 'COMPACT_8_additions', 'policy': identity(COMPACT, compact_path), 'paths': [r['path'] for r in compact_policy['modules']]})

NATIVE_STACK = literal(PARENT, 'verification/native-three-proof/source_policy.py', 'NATIVE_STACK')
require(NATIVE_STACK == 'b4e8e58f41fcd8fc9c1df1c9ad6c1a16fc37ffe2', 'frontier projection changed')
require(git('rev-parse', NATIVE_STACK + '^{tree}').decode().strip() == '75991d9af7dbf45da720825237cb7e6aec1bc9ac', 'frontier projection tree changed')
frontier_paths = []
refactored = literal(PARENT, 'verification/native-three-proof/frontier.py', 'REFACTORED')
for line in git('diff', '--name-status', '--no-renames', COMPACT, NATIVE_STACK, '--', 'Zeta23').decode().splitlines():
    status, p = line.split('\t')
    require(p.endswith('.lean') and status in {'A', 'M'}, 'unexpected frontier source operation')
    require(tree(PARENT)[p] == tree(NATIVE_STACK)[p], 'frontier integrated source differs: ' + p)
    if status == 'M':
        require(p in refactored and stage_raw(p) == raw(COMPACT, p), 'frontier preimage differs: ' + p)
    else:
        require(p not in effective, 'frontier addition overwrites source: ' + p)
    install(p, NATIVE_STACK, p, 'NATIVE_FRONTIER_PROJECTION')
    frontier_paths.append(p)
overlay_steps.append({'label': 'NATIVE_FRONTIER', 'driver': identity(PARENT, 'verification/native-three-proof/frontier.py'), 'projection_commit': NATIVE_STACK, 'paths': frontier_paths})

v3_path = 'verification/opica-round7/COMPATIBILITY_V3.json'
v3_policy = json.loads(raw(PARENT, v3_path))
for row in v3_policy['rows']:
    p = row['path']
    before = stage_raw(p)
    require(blob(before) == row['before'], 'V3 overlay preimage differs: ' + p)
    text = before.decode()
    for replacement in row['replacements']:
        require(text.count(replacement['before']) == 1, 'V3 exact occurrence differs: ' + p)
        text = text.replace(replacement['before'], replacement['after'], 1)
    after = text.encode()
    require(blob(after) == row['after'], 'V3 overlay output differs: ' + p)
    cache[blob(after)] = after
    effective[p] = (blob(after), {'source_commit': PARENT, 'source_path': v3_path, 'origin': 'V3_EXACT_REPLACEMENTS', 'before_git_blob': row['before']})
overlay_steps.append({'label': 'V3_12_replacements', 'policy': identity(PARENT, v3_path), 'paths': [r['path'] for r in v3_policy['rows']]})

# R23 replay adds project sources only within the two current Step4 directories;
# the dedicated prepare then overwrites all those directories from assigned HEAD.
outside_step4 = git('diff', '--name-only', PARENT, R23, '--', '*.lean', ':!Zeta23/Step4Compression/**', ':!Zeta23Arithmetic/Research/Step4Compression/**', ':!verification/**').decode().splitlines()
require(not outside_step4, 'R23 has unaccounted project sources outside current overlay')
for p in tree(BASE):
    if p.endswith('.lean') and p.startswith(STEP4):
        install(p, BASE, p, 'ASSIGNED_STEP4_OVERLAY')

def effective_source(module):
    p = module.replace('.', '/') + '.lean'
    if p not in effective:
        return None
    oid, origin = effective[p]
    return raw_oid(oid), origin

effective_cones = {key: project(start, effective_source) for key, start in roots.items()}
for step in overlay_steps:
    paths = set(step['paths'])
    step['cone_intersections'] = {key: sorted(paths & {r['path'] for r in cone['files']}) for key, cone in effective_cones.items()}

# Round2 composition has one additional analytic overlay; original direct-S3
# does not. Its effect on registered s3-actual is recorded independently.
analytic_path = 'verification/step4-pr333/integration-20261209/analytic/compatibility/manifest.json'
analytic_policy = json.loads(raw(BASE, analytic_path))
analytic_intersections = {key: sorted({r['path'] for r in analytic_policy['rows']} & {r['path'] for r in cone['files']}) for key, cone in effective_cones.items()}
stage_differences = {}
for key, cone in effective_cones.items():
    stage_differences[key] = [r for r in cone['files'] if tree(BASE).get(r['path']) != r['git_blob']]

live_changes = git('diff', '--name-status', BASE, LIVE, '--', '*.lean').decode().splitlines()
require(live_changes == ['M\tZeta23Arithmetic/Research/Step4Compression/S3/SourceMatch.lean'], 'live source drift outside stated SourceMatch repair')
base_module = 'Zeta23Arithmetic.Lib.General.LinearAlgebra.Base'
for key in fixtures:
    require(effective_cones[key]['topological_project_order'][0] == base_module, 'first actual prerequisite differs')

cache_observations = []
for root in (Path('/workspace/scratch/66d7253e91a0/minimal-stage/.lake/packages/mathlib'), Path('/workspace/scratch/ea6e8b13419d/mathlib')):
    item = {'path': str(root), 'exists': root.exists(), 'Mathlib_source_exists': (root / 'Mathlib.lean').is_file(), 'Mathlib_olean_exists': (root / '.lake/build/lib/lean/Mathlib.olean').is_file(), 'observation': 'READ_ONLY_SOURCE_AND_OBJECT_PRESENCE; no compiler/import validity check'}
    if root.exists():
        item['source_git_head'] = subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD']).decode().strip()
        if item['Mathlib_source_exists']:
            b = (root / 'Mathlib.lean').read_bytes()
            item['Mathlib_source_sha256'] = sha(b)
            item['Mathlib_source_git_blob'] = blob(b)
    cache_observations.append(item)

registry = json.loads(raw(BASE, 'verification/step4-pr333/r2-integration-20261210/SUPPLEMENTAL_ROOTS.json'))
scope_modules = set(effective_cones['s3_actual_candidate_and_fixture_union']['topological_project_order'])
registered_used = [{'id': row['id'], 'scope': row['scope'], 'module': row['module'], 'root': row['root']} for row in registry['roots'] if row['module'] in scope_modules]

config = (literal(R7, 'verification/opica-native-terminal/epoch.py', 'CONFIG') + literal(STRICT, 'verification/opica-strict-step4/stage.py', 'LAKE_CONFIG') + literal(COMPACT, 'verification/compact-window/stage.py', 'LAKE_CONFIG'))
for name in ('NativeWindowsSolution', 'NativeDisplacementSolution'):
    config += '\n[[lean_lib]]\nname = "' + name + '"\nsrcDir = "native_three_comparator"\n'
require(sha(config.encode()) == '8f8e65664a425e1b6d3d1323d1e41df5ba7c603b7bdabe3976ddd7f253aeb272', 'compact configuration reconstruction differs')

report = {
    'schema': 'R3_S3_NARROW_SOURCE_IMPORT_PROJECTION_V1',
    'status': 'SOURCE_ONLY; no historical stage receipt or proof qualification',
    'assigned_commit': BASE, 'assigned_tree': TREE,
    'execution': {'lean': False, 'lake': False, 'cache_mutation': False, 'historical_worktree': False, 'proof_acceptance': False, 'independent_supplier_admitted': False},
    'parser': identity(BASE, parser_path),
    'prior_projection': {'path': str(PRIOR), 'sha256': sha(prior_raw), 'retained_files_reauthenticated': len(prior['files']), 'historical_receipt': prior['receipt']},
    'port_manifest': identity(BASE, port_path), 'source_lock': identity(BASE, lock_path),
    'fixtures': {key: {**identity(BASE, path), 'generated_alias': alias, 'imports': imports(raw(BASE, path).decode())} for key, (path, alias) in fixtures.items()},
    'source_change_authentication': {
        'prior_to_assigned': git('diff', '--name-status', OLD, BASE, '--', '*.lean').decode().splitlines(),
        'assigned_to_live': live_changes,
        'live_SourceMatch': {'path': 'Zeta23Arithmetic/Research/Step4Compression/S3/SourceMatch.lean', 'source_commit': LIVE, 'git_blob': tree(LIVE)['Zeta23Arithmetic/Research/Step4Compression/S3/SourceMatch.lean'], 'authentication': 'COMMIT_TREE_IDENTITY_ONLY; live proof source not substituted into assigned-base projection'},
        'assigned_SourceMatch': identity(BASE, 'Zeta23Arithmetic/Research/Step4Compression/S3/SourceMatch.lean'),
    },
    'compact_lake_configuration': {'bytes': len(config.encode()), 'sha256': sha(config.encode()), 'reconstruction': 'R7 epoch CONFIG + strict LAKE_CONFIG + compact LAKE_CONFIG + exact native-three comparator append'},
    'cones_from_assigned_commit': cones,
    'cones_from_effective_compact_source_lookup': effective_cones,
    'historical_source_projection': {'label': 'NARROW_IN_MEMORY_PROJECTION_ONLY; no full-stage receipt', 'recipe': [R7, STRICT, COMPACT, NATIVE_STACK, PARENT, R23, BASE], 'overlay_steps': overlay_steps, 'r23_project_changes_outside_step4': outside_step4, 'effective_files_differing_from_assigned_commit': stage_differences, 'round2_additional_analytic_policy': identity(BASE, analytic_path), 'round2_analytic_overlay_intersections': analytic_intersections},
    'retained_authentication': retained_auth,
    'registered_candidate_modules_reached_by_s3_actual': registered_used,
    'first_actual_dependency_barrier': {
        'source': identity(BASE, 'Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.lean'),
        'line': 9, 'text': 'import Mathlib',
        'all_three_fixture_first_prerequisites': base_module,
        'no_unavailable_immutable_project_source': all(not c['missing_project_modules'] for c in effective_cones.values()),
        'cache_observations': cache_observations,
        'compiler_diagnostic_observed': False,
        'interpretation': 'Source import availability barrier, not a new Lean source failure. A narrow generic frame-rank cache cannot alone satisfy this full Mathlib umbrella import.',
    },
    'smallest_next_actual_commands': {
        'status': 'NOT_EXECUTED; prerequisites must be built and authenticated; source projection is not a full-stage receipt',
        'working_directory': '$STAGE',
        'first_project_prerequisite': ['lake', 'env', 'lean', '--tstack=400000', '-DmaxHeartbeats=4000000', '-o', '$STAGE/.lake/build/lib/lean/Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.olean', 'Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.lean'],
        'smallest_literal_fixture': ['lake', 'env', 'bash', '-c', 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', '_', '$OUT/objects', '--tstack=400000', '-DmaxHeartbeats=800000', '--root=$OUT/packet/source', '-o', '$OUT/objects/R2Expected/F006.olean', '$OUT/packet/source/R2Expected/F006.lean'],
        'fixture_prerequisite_order_key': 'cones_from_effective_compact_source_lookup.row_positive_fixture.topological_project_order',
        'fixture_prerequisite_project_count': 705,
        'registered_s3_actual_fixture_union_prerequisite_count': 719,
        'registered_fixture_order': ['R2Expected.F006', 'R2Expected.F007'],
    },
    'limitations': ['A source import graph is not a declaration type/value/structural/instance graph.', 'The historical compact source recipe was reconstructed in memory and narrowly authenticated; none of its full-stage validators or receipts was executed or forged.', 'The source-only projection does not prove availability or validity of any compiled object.'],
}
# Deduplicate large inventories across projections while preserving exact orders.
shared_files, shared_graph = {}, {}
for collection in (cones, effective_cones):
    for cone in collection.values():
        files = cone.pop('files')
        file_keys = []
        for r in files:
            key = r['path'] + '@' + r['git_blob'] + ':' + r['origin']
            shared_files[key] = r
            file_keys.append(key)
        cone['file_keys'] = file_keys
        for module, dependencies in cone.pop('graph').items():
            key = module + '@' + (tree(BASE)[module.replace('.', '/') + '.lean'] if collection is cones else effective[module.replace('.', '/') + '.lean'][0])
            if key in shared_graph:
                require(shared_graph[key] == dependencies, 'same source has inconsistent import graph')
            shared_graph[key] = dependencies
file_ids = {key: i for i, key in enumerate(sorted(shared_files))}
for collection in (cones, effective_cones):
    for cone in collection.values():
        cone['file_inventory_ids'] = [file_ids[key] for key in cone.pop('file_keys')]
report['shared_source_inventory'] = [shared_files[key] for key in sorted(shared_files)]
report['shared_import_graph'] = shared_graph
temporary = OUT.with_suffix('.json.tmp')
temporary.write_text(json.dumps(report, separators=(',', ':'), sort_keys=True) + '\n')
temporary.replace(OUT)
batch.stdin.close()
batch.wait()
print(json.dumps({'report': str(OUT), 'bytes': OUT.stat().st_size, 'retained_authenticated': len(retained_auth), 'assigned_commit_cone_counts': {k: v['project_module_count'] for k, v in cones.items()}, 'effective_compact_cones': {k: {'count': v['project_module_count'], 'counts': v['counts'], 'missing': v['missing_project_modules'], 'whole_mathlib_importers': [r['path'] for r in v['whole_mathlib_importers']]} for k, v in effective_cones.items()}}, indent=2))
