"""Extract the S1–N2 inventory exclusively from immutable assigned-base Git blobs."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import ast
import hashlib
import json
import subprocess

REPO = Path('/workspace/scratch/fa3474df7a83/source')
BASE = '9f62bf89b4e86adcdfea155c2322859bed000bdd'
TREE = '5065d9c3573765299fa37fc03ae72edc8f6b9a4d'
OUT = Path('/workspace/scratch/fa3474df7a83/evidence-inputs/BASELINE_INVENTORY.json')
P = 'verification/step4-pr333/'


def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO)


assert git('rev-parse', BASE + '^{tree}').decode().strip() == TREE
entries = {}
for record in git('ls-tree', '-r', '-z', BASE).split(b'\0'):
    if not record:
        continue
    header, path = record.split(b'\t', 1)
    mode, kind, oid = header.decode().split()
    entries[path.decode()] = {'mode': mode, 'type': kind, 'blob': oid}


@lru_cache(maxsize=None)
def raw(path):
    assert entries[path]['type'] == 'blob', path
    data = git('show', BASE + ':' + path)
    actual = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    assert actual == entries[path]['blob'], path
    return data


def document(path):
    return json.loads(raw(path))


def identity(path):
    data = raw(path)
    return {'path': path, 'git_blob': entries[path]['blob'],
            'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data),
            'mode': entries[path]['mode']}


def canonical_hash(value):
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def function_source(path, name):
    text = raw(path).decode()
    nodes = [node for node in ast.parse(text).body
             if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name == name]
    assert len(nodes) == 1, (path, name)
    return ast.get_source_segment(text, nodes[0])


def constants(path, requested):
    text = raw(path).decode()
    answer = {}
    for node in ast.parse(text).body:
        if not isinstance(node, ast.Assign):
            continue
        for target in node.targets:
            if isinstance(target, ast.Name) and target.id in requested:
                value = ast.literal_eval(node.value)
                answer[target.id] = {
                    'value': sorted(value) if isinstance(value, set) else value,
                    'literal_source': ast.get_source_segment(text, node),
                    'python_type': type(value).__name__}
    assert set(answer) == set(requested), (path, requested, answer.keys())
    return answer


contracts_path = P + 'CONTRACTS.json'
routes_path = P + 'integration-20261209/UNIT_ROUTES.json'
r2_path = P + 'r2-integration-20261210/SUPPLEMENTAL_ROOTS.json'
inputs_path = P + 'r2-integration-20261210/INPUTS.json'
candidates_path = P + 'CANDIDATES.json'
lock_path = P + 'SOURCE_LOCK.json'
scopes_path = P + 'integration-20261209/analytic/scopes.json'
analytic_checks_path = P + 'integration-20261209/analytic/checks.py'
closure_path = P + 'closure_successor.py'
host_scope_path = P + 'integration-20261209/native/scope.py'
host_qualify_path = P + 'integration-20261209/native/qualify.py'
host_checks_path = P + 'integration-20261209/native/checks.py'

contracts = document(contracts_path)
routes = document(routes_path)
r2 = document(r2_path)
inputs = document(inputs_path)
candidates = document(candidates_path)
lock = document(lock_path)
scopes = document(scopes_path)
owned = [u for u in contracts['units'] if u['owner'] == 's1-n2']
owned_routes = [u for u in routes['units'] if u['owner'] == 's1-n2']
owned_candidates = [u for u in candidates['units'] if u['owner'] == 's1-n2']
owned_ids = [u['unit_id'] for u in owned]
assert len(owned) == len(set(owned_ids)) == len(owned_routes) == 15
assert set(owned_ids) == {u['unit_id'] for u in owned_routes}
assert len(contracts['units']) == len(routes['units']) == inputs['original_unit_count'] == 186
assert len({u['unit_id'] for u in contracts['units']}) == 186
assert {u['unit_id'] for u in contracts['units']} == {u['unit_id'] for u in routes['units']}
assert routes['source_contracts_blob'] == entries[contracts_path]['blob']
assert routes['source_candidates_blob'] == entries[candidates_path]['blob']


def frozen_map_check(mapping, expected_count):
    mismatches = [{'path': path, 'frozen_blob': blob,
                   'assigned_base_blob': entries.get(path, {}).get('blob')}
                  for path, blob in sorted(mapping.items())
                  if entries.get(path, {}).get('blob') != blob]
    assert len(mapping) == expected_count and not mismatches
    return {'record_count': len(mapping), 'matching_assigned_base_blobs': len(mapping),
            'mismatches': mismatches,
            'complete_mapping_sha256_canonical_json': canonical_hash(mapping),
            'mapping_source': inputs_path,
            'scope': 'Every entry in the complete frozen mapping, not only this lane.'}


fixture_check = frozen_map_check(inputs['frozen_expected_blobs'], 136)
registry_check = frozen_map_check(inputs['frozen_registry_blobs'], 5)
registry_check['entries'] = [dict(identity(path), frozen_blob=blob)
                             for path, blob in sorted(inputs['frozen_registry_blobs'].items())]

r2_roots = [r for r in r2['roots'] if r['lane'] == 'R2-06']
assert len(r2_roots) == 7
assert [r['id'] for r in r2_roots] == ['R2-06.%02d' % i for i in range(1, 8)]
assert set(r2['scopes']['s1-obstructions']['root_ids']) == {r['id'] for r in r2_roots}
r2_fixture_paths = {r['fixture'] for r in r2_roots}
r2_fixtures = [f for f in r2['fixtures'] if f['path'] in r2_fixture_paths]
assert len(r2_fixtures) == 1
r2_identity_comparisons = []
for r in r2_roots:
    actual = identity(r['source'])
    assert r['source_blob'] == actual['git_blob']
    assert r['source_sha256'] == actual['sha256']
    r2_identity_comparisons.append({'root_id': r['id'], 'source': r['source'],
                                   'registered_blob_matches_assigned_base': True,
                                   'registered_sha256_matches_assigned_base': True})
for f in r2_fixtures:
    actual = identity(f['path'])
    assert f['blob'] == actual['git_blob'] and f['sha256'] == actual['sha256']

selected_scopes = {name: scopes['scopes'][name] for name in ['s1', 's1-original']}
fixture_paths = {
    P + 'expected/GenericExpected.lean',
    P + 'expected/WeightedExpected.lean',
    P + 'expected/WeightedSuccessorExpected.lean',
    *r2_fixture_paths,
}
for scope in selected_scopes.values():
    for f in scope['fixtures']:
        fixture_paths.add(f['path'])
        assert identity(f['path'])['sha256'] == f['sha256']
fixture_identities = []
for path in sorted(fixture_paths):
    item = identity(path)
    item['in_original_136_fixture_mapping'] = path in inputs['frozen_expected_blobs']
    if item['in_original_136_fixture_mapping']:
        item['frozen_original_blob'] = inputs['frozen_expected_blobs'][path]
        assert item['frozen_original_blob'] == item['git_blob']
    fixture_identities.append(item)
assert len(fixture_identities) == 7

source_paths = {path for path in entries
                if path.startswith('Zeta23/Step4Compression/Weighted/S1/') and path.endswith('.lean')}
assert len(source_paths) == 15
for scope in selected_scopes.values():
    source_paths.update(r['module'].replace('.', '/') + '.lean' for r in scope['roots'])
source_paths.update(r['source'] for r in r2_roots)
for unit in owned:
    for field in ['planned_file', 'target_definition_file']:
        if unit.get(field):
            source_paths.add(unit[field])
for route in owned_routes:
    source_paths.update(r['file'] for r in route['effective_candidate_mappings'])
# These are the direct R2 imports and the actual growth source used by the paper audit.
context_paths = {
    'Zeta23/Step4Compression/Common/RateLemmas.lean',
    'Zeta23/Step4Compression/Weighted/S2/SelectedPrimeConsequences.lean',
    'Zeta23/OPICATerminal/Analytic/Weighted/GeneralWeightedGrowth.lean',
}
source_paths.update(context_paths)
source_identities = [identity(path) for path in sorted(source_paths)]

comparators = r2['comparators']
for comparator in comparators:
    assert identity(comparator['path'])['sha256'] == comparator['sha256']
input_paths = {
    contracts_path, routes_path, r2_path, inputs_path, candidates_path, lock_path, scopes_path,
    analytic_checks_path, closure_path, host_scope_path, host_qualify_path, host_checks_path,
    *(inputs['frozen_registry_blobs'].keys()), *(c['path'] for c in comparators),
}

original_expected_files = {'GenericExpected.lean', 'WeightedExpected.lean', 'WeightedSuccessorExpected.lean'}
expected_source_provenance = {
    key: value for key, value in candidates['expected_type_sources'].items()
    if key.removesuffix('.lean') + '.lean' in original_expected_files
}
# Preserve the original dictionary keys even where they use module labels.
if len(expected_source_provenance) != 3:
    expected_source_provenance = {
        key: value for key, value in candidates['expected_type_sources'].items()
        if any(name.removesuffix('.lean') in key for name in original_expected_files)
    }
assert len(expected_source_provenance) == 3

mandatory_owned = [uid for uid in contracts['support_acceptance']['mandatory_all_units'] if uid in owned_ids]
scalar_acceptance = {key: value for key, value in contracts['support_acceptance'].items()
                     if not isinstance(value, (list, dict))}
route_mappings = [mapping for route in owned_routes for mapping in route['effective_candidate_mappings']]
assert len(route_mappings) == 9
assert Counter(m['epoch'] for m in route_mappings) == {'compact': 8, 'generic': 1}

inventory = {
    'schema': 'R3_S1_N2_ASSIGNED_BASE_INVENTORY_V1',
    'assigned_base_commit': BASE,
    'assigned_base_tree': TREE,
    'authority': 'SOURCE_INVENTORY_ONLY_NOT_PROOF_RECEIPT',
    'extraction': {
        'content_source': 'git show <assigned_base_commit>:<path>; never current worktree file contents',
        'object_source': 'git ls-tree -r -z <assigned_base_commit>',
        'object_verification': 'Every hashed file is also checked with the Git blob SHA-1 object framing.',
        'copied_objects': 'JSON object values are preserved verbatim in meaning; original raw-byte identities are supplied separately.',
        'canonical_hash_format': 'UTF-8 JSON, sorted keys, ensure_ascii=false, separators=(comma,colon).',
        'writes': 'Only this inventory and its extraction script outside the source checkout.',
        'scope_limit': 'All owned original objects and relevant scope objects; not all 186 global unit objects.',
    },
    'claim_firewall': {
        'baseline_claim_flags': routes['claim_flags'],
        'inventory_admits_supplier': False,
        'inventory_accepts_proof': False,
        'inventory_discharges_original_unit': [],
        'status_interpretation': 'All copied implementation, proof, graph, dependency-authentication, and qualification statuses are historical fields at the assigned base. They are not new execution results and are not promoted or inferred here.',
        'worktree_preservation_scope': 'This file verifies frozen mappings against the assigned base only. The final added-path and complete-tree preservation comparison is a separate parent-owned artifact.',
    },
    'global_census': {
        'contracts_units': len(contracts['units']),
        'unique_contract_unit_ids': len({u['unit_id'] for u in contracts['units']}),
        'routing_units': len(routes['units']),
        'contracts_and_routing_unit_id_sets_equal': True,
        'historical_frozen_census_object': routes['frozen_census'],
        'original_fixture_mapping': fixture_check,
        'original_registry_mapping': registry_check,
        'r2_declared_original_counts': {key: r2[key] for key in ['original_contract_units', 'original_expected_files', 'original_registries']},
    },
    'owned_original_contracts': {
        'source': contracts_path,
        'owner': 's1-n2',
        'count': len(owned),
        'unit_ids': owned_ids,
        'role_counts': dict(sorted(Counter(u['role'] for u in owned).items())),
        'objects': owned,
        'contract_authority': contracts['authority'],
        'support_acceptance_scalar_policy': scalar_acceptance,
        'mandatory_all_units_owned_subset': mandatory_owned,
        'mandatory_all_units_owned_subset_note': 'This is an explicitly selected subset of the full baseline list, not a replacement global acceptance list.',
    },
    'owned_effective_routing': {
        'source': routes_path,
        'count': len(owned_routes),
        'objects': owned_routes,
        'source_contracts_blob': routes['source_contracts_blob'],
        'source_candidates_blob': routes['source_candidates_blob'],
        'epoch_objects': routes['epochs'],
        'effective_mapping_count': len(route_mappings),
        'effective_mapping_epoch_counts': dict(sorted(Counter(m['epoch'] for m in route_mappings).items())),
        'empty_mapping_unit_ids': [r['unit_id'] for r in owned_routes if not r['effective_candidate_mappings']],
        'empty_mapping_interpretation': 'An empty effective candidate mapping is not a claim that the source has no declaration. Retained supplier and terminal bodies are inventoried by source identity without admitting them.',
        'candidate_registry_owned_objects': owned_candidates,
    },
    'original_expected_source_provenance': {
        'source': candidates_path,
        'expected_type_sources_selected': expected_source_provenance,
        'expected_source_corrections_selected': [x for x in candidates['expected_source_corrections'] if x['file'] in original_expected_files],
    },
    'baseline_compiler_identity_objects': {
        'source_lock_path': lock_path,
        'host': lock['host'],
        'compact': lock['compact'],
        'source_lock_qualification': lock['qualification'],
        'r2_registry_compiler': r2['compiler'],
        'note': 'Pinned metadata only; no installed-toolchain, compilation, or cache authentication is asserted.',
    },
    'r2_06': {
        'source': r2_path,
        'donor': r2['donors']['R2-06'],
        'root_count': len(r2_roots),
        'root_objects': r2_roots,
        'fixture_objects': r2_fixtures,
        'scope_objects': {'s1-obstructions': r2['scopes']['s1-obstructions']},
        'registry_policy_objects': {key: r2[key] for key in ['assignment_baseline', 'composed_parent_at_registry_authoring', 'original_contract_discharge', 'independent_supplier_admitted', 'proof_acceptance', 'claim_status', 'qualification_note', 'generic_scope_note', 'required_gates', 'allowed_axioms']},
        'comparator_objects': comparators,
        'source_identity_comparisons': r2_identity_comparisons,
        'fixture_registered_blob_and_sha256_match_assigned_base': True,
    },
    'earlier_s1_analytic_scope_objects': {
        'source': scopes_path,
        'metadata': {key: scopes[key] for key in ['schema', 'compiler', 'epoch', 'mathlib', 'original_contract_units', 'supplier_promotions']},
        'objects': selected_scopes,
        'root_counts': {name: len(scope['roots']) for name, scope in selected_scopes.items()},
    },
    'exact_dependency_policy': {
        'status': 'POLICY_SOURCE_EXTRACTED_NOT_EXECUTED',
        'analytic_checks': {
            'source': analytic_checks_path,
            'constants': constants(analytic_checks_path, ['FORBIDDEN', 'PROJECTS', 'EXTERNALS']),
            'audit_graph_function_literal': function_source(analytic_checks_path, 'audit_graph'),
        },
        'closure_constants': {
            'source': closure_path,
            'constants': constants(closure_path, ['CHANNELS', 'KINDS', 'AXIOMS', 'STANDARD']),
        },
        'host_s1_03': {
            'scope_name': 's1-generic',
            'selector_source': host_scope_path,
            'selector_function_literal': function_source(host_scope_path, 's1_generic'),
            'qualifier_source': host_qualify_path,
            'rows_for_function_literal': function_source(host_qualify_path, 'rows_for'),
            'checks_source': host_checks_path,
            'audit_graph_function_literal': function_source(host_checks_path, 'audit_graph'),
            'note': 'The exact registered host route and its audit implementation are retained without asserting that this route executed or passed.',
        },
    },
    'source_identities': {
        'scope': 'All 15 assigned-base S1 Lean files, the common source named by S1 scopes, and three explicitly relevant R2/growth context files. This is not a transitive dependency-closure claim.',
        'count': len(source_identities),
        'objects': source_identities,
    },
    'fixture_identities': {
        'count': len(fixture_identities),
        'objects': fixture_identities,
        'scope': 'Three relevant original global fixtures, three preserved S1 successor fixtures, and the R2-06 fixture.',
    },
    'input_identities': [identity(path) for path in sorted(input_paths)],
}
OUT.parent.mkdir(parents=True, exist_ok=True)
OUT.write_text(json.dumps(inventory, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'path': str(OUT), 'bytes': OUT.stat().st_size,
                  'sha256': hashlib.sha256(OUT.read_bytes()).hexdigest(),
                  'owned_contracts': len(owned), 'owned_routes': len(owned_routes),
                  'r2_roots': len(r2_roots), 'original_units': len(contracts['units']),
                  'original_fixtures_verified': fixture_check['matching_assigned_base_blobs'],
                  'original_registries_verified': registry_check['matching_assigned_base_blobs'],
                  'source_identities': len(source_identities),
                  'fixture_identities': len(fixture_identities),
                  'input_identities': len(input_paths)}, indent=2))
