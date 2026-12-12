#!/usr/bin/env python3
"""Build source-audit artifacts, not Lean proof or closure receipts.

Reads only immutable git objects from the assigned base. Writes only this audit
folder. It does not import candidate Lean code, modify registries, build Lean,
or evaluate a proposed policy on a real compiler-exported graph.
"""
from __future__ import annotations

import ast
import hashlib
import json
import re
import subprocess
from pathlib import Path

import jsonschema

REPO = Path('/workspace/scratch/a579a155ea87/zeta-23-lean')
OUT = Path(__file__).resolve().parent
BASE = '9f62bf89b4e86adcdfea155c2322859bed000bdd'
ARITH = 'Zeta23Arithmetic.Research.Step4Compression.'
CONT, S3, COMMON, S34 = (ARITH + s for s in ('Continuation.', 'S3.', 'Common.', 'S34.'))
V = 'verification/step4-pr333/'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args])


def source(path, commit=BASE):
    return git('show', commit + ':' + path)


def identity(path, commit=BASE):
    content = source(path, commit)
    return dict(path=path, source_commit=commit,
                blob=git('rev-parse', commit + ':' + path).decode().strip(),
                sha256=hashlib.sha256(content).hexdigest(), bytes=len(content))


def save(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


contracts = json.loads(source(V + 'CONTRACTS.json'))
candidates = json.loads(source(V + 'CANDIDATES.json'))
routes = json.loads(source(V + 'integration-20261209/UNIT_ROUTES.json'))
r2 = json.loads(source(V + 'r2-integration-20261210/SUPPLEMENTAL_ROOTS.json'))
original = [u for u in contracts['units'] if u['owner'] == 's3']
require(len(contracts['units']) == 186 and len(original) == 22, 'frozen census changed')
route_by_id = {u['unit_id']: u for u in routes['units']}
candidate_by_id = {u['unit_id']: u for u in candidates['units'] if u['owner'] == 's3'}
bindings = {}


def bind(name, module):
    if name in bindings:
        require(bindings[name]['module'] == module, 'conflicting origin for ' + name)
        return name
    path = module.replace('.', '/') + '.lean'
    text = source(path).decode()
    token = name.rsplit('.', 1)[-1]
    pattern = re.compile(r'^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure)\s+(?:[A-Za-z0-9_]+\.)*' + re.escape(token) + r'\b')
    lines = [i for i, line in enumerate(text.splitlines(), 1) if pattern.search(line)]
    require(len(lines) == 1, f'declaration not uniquely located: {name} in {path}: {lines}')
    bindings[name] = dict(module=module, **identity(path), declaration_line=lines[0],
                          namespace_confirmation='SOURCE_REVIEW; lexical line is not a Lean-origin receipt')
    return name


def c(name, module):
    return bind(CONT + name, CONT + module)


def d(name, module):
    return bind('Data.' + name, CONT + module)


def s(name, module='IndependentSupplier'):
    return bind(S3 + name, S3 + module)


def co(name):
    return bind(COMMON + name, COMMON + 'EndgameReceivers')


# Actual source normalization / rank, kept separate from trace and F3/F4.
kernel = c('m47_kernel_rank_bound', 'M47FrameRank')
kernel_group = [c('m47_family_mass_le', 'M47FrameRank'),
                c('m42_orthonormal_diag_charge', 'M42FrameCharge')]
rowpos = d('m47_actual_positive_row_candidate', 'M47ActualRowRank')
row_group = [d('m47_actual_row_rank_candidate', 'M47ActualRowRank'),
             bind('Filling.Fits.m47_good_rank', CONT + 'M47ActualRowRank'),
             c('m47_good_image_rank', 'M47FrameRank'), kernel, *kernel_group,
             bind('Filling.Fits.m21_normalized_gram', CONT + 'M21PreSpreadCandidates'),
             bind('Filling.Fits.m21_bad_mass', CONT + 'M21PreSpreadCandidates'),
             bind('Data.columnCoords', 'Zeta23Arithmetic.New.Seesaw.BesselGeneric'),
             bind('Filling.Fits.columnCoords', 'Zeta23Arithmetic.New.Filling.ColumnCoords')]

strong = d('m43_actual_blocks_candidate', 'M43ActualBlocks')
strong_group = [c(n, m) for n, m in [
    ('m43_split_eigencopies', 'M43EigenCopies'),
    ('m43_group_copies', 'M43Grouping'),
    ('m43_unitary_intertwiner', 'M43Intertwiners'),
    ('m43_intertwiner_gram_scalar', 'M43Intertwiners'),
    ('m43_matrix_irreducible', 'M43Coordinates'),
    ('m43_matrix_inequivalent', 'M43Coordinates'),
    ('m43_vector_block_entry', 'M43CommonBasisCore'),
    ('m43_matrix_covariance', 'M43OrbitMatrixCore'),
    ('m43_invariant_copy_matrix', 'M43OrbitMatrixCore')]]
strong_group += [d(n, m) for n, m in [
    ('m35_physical_unitary', 'M35ActualOrbit'),
    ('m35_physical_range_covariance', 'M35ActualOrbit'),
    ('m35_physical_mean_commutes', 'M35OrbitAverage'),
    ('m35_physical_mean_symmetric', 'M35OrbitAverage'),
    ('m35_physical_mean_energy', 'M35OrbitAverage'),
    ('m35_lifted_dim', 'M35PhysicalEnergy')]]

# This group is required for actual trace-based routes, not the row-positive root.
trace_group = [d('m42_actual_trace_candidate', 'M42ActualTrace'),
               d('m42_unramified_trace_candidate', 'M42ActualTrace'),
               d('m42_actual_range_loss', 'M42ActualTrace'),
               bind('Filling.Fits.m42_unramified_trace', CONT + 'M42FillingTrace'),
               bind('Filling.Fits.m21_normalized_energy', CONT + 'M21PreSpreadCandidates'),
               bind('Filling.Fits.m21_positive_range', CONT + 'M21PreSpreadCandidates'),
               bind('Data.finrank_rows_le_mass', 'Zeta23Arithmetic.New.Filling.RowDimension'),
               bind('Filling.sum_le_of_positive_type', 'Zeta23Arithmetic.New.Filling.Moments'),
               c('m24_actual_gain_of_comap', 'M24SourceRankTransport'),
               c('m24_actual_ramified_range', 'M24SourceRankTransport'),
               c('m24_ramification_scalar', 'M24SourceRankTransport'),
               bind('Data.ramifyingOp_finrank_comap_and_short', 'Zeta23Arithmetic.New.Columns.ChainValuation')]

direct_enough = c('m47_direct_enough_supplier_candidate', 'M47DirectEnough')
direct_spectral = c('m47_direct_spectral_supplier_candidate', 'M47DirectSpectral')
actual_isotypic = d('m43_actual_isotypic_candidate', 'M43IsotypicJoin')
half80 = d('m42_actual_half80_candidate', 'M42SpectralHalf')
direct_enough_group = [direct_enough,
    d('m47_exact_enough_candidate', 'M47DirectEnough'),
    d('m47_actual_distinct_gain103_candidate', 'M47DirectEnough'),
    c('m23_exact_enough_of_paid_gain', 'M23ActualRankReceiver'), rowpos]
direct_spectral_group = [direct_spectral,
    d('m47_direct_spectral_candidate', 'M47DirectSpectral'), half80]
isotypic_group = [d('m43_isotypic_supplier_candidate', 'M43IsotypicJoin'),
    actual_isotypic, d('m43_isotypic_of_lifted_energy', 'M43IsotypicJoin'), strong,
    d('m35_isotypic_of_physical_blocks', 'M35IsotypicReceiver'),
    d('m35_actual_lifted_energy', 'M35PhysicalEnergy'),
    d('m42_actual_petersson_half_candidate', 'M42M35Bridge'), half80]
short = bind('Data.short_forms', 'Zeta23Arithmetic.New.Endgame.ShortAndEnough')
short_group = [c('m48_exact_short_of_enough_normalization', 'M48ShortWitness'),
               c('m48_retained_normalization_candidate', 'M48RetainedShort'), short]
terminal_group = [co('rh_of_star_supply'), co('star_of_exact_covolume'),
                  co('retained_selector'),
                  bind('Data.s3_integral_forms_long_of_row_pos', S3 + 'LongFormsOfRowPos'),
                  bind('Data.abs_mainHeight_add_remainder_le', 'Zeta23Arithmetic.New.Endgame.ShortAndEnough')]
spectral_to_enough = bind(S34 + 'exact_enough_of_source_spectral_coverage', S34 + 'JointCoverage')
isotypic_to_spectral = s('spectral_coverage_of_isotypic', 'SourceMatch')
block_tail = s('coverage_of_block_tail_count', 'IsotypicSpectrum')

forbidden = {
    'kernel_bypasses': ['sorryAx', 'Lean.ofReduceBool', 'Lean.trustCompiler'],
    'strict_s3': ['Data.enough_forms', 'Data.finrank_rows_ne_zero', 'Data.ramifiedColumns_fill_rows',
                  'Filling.Fits.exists_translate_finrank_comap_le', 'exists_few_translates',
                  'Data.exists_family_covolumeSq_le', 'Data.integral_forms_long',
                  'star_inequality', 'eventually_primeError_le_rpow'],
    'assembly_old': ['Data.heightLe_volume_ratio_sq', 'star_inequality', 'eventually_primeError_le_rpow',
                     CONT + 'm49_remainder_eleven_half', CONT + 'm49_quotient_receipt', CONT + 'm49_paired_lower'],
    'coverage_direct_alternative': [actual_isotypic],
    'coverage_isotypic_alternative': [direct_spectral],
    'direct_enough_alternative': [actual_isotypic]
}


def frozen_assignment(path, name):
    """Evaluate only literal string/list/set addition in a frozen constant."""
    def value(node):
        if isinstance(node, ast.Constant):
            return node.value
        if isinstance(node, ast.Name) and node.id in {'CONT', 'ARITH', 'S3', 'COMMON'}:
            return {'CONT': CONT, 'ARITH': ARITH, 'S3': S3, 'COMMON': COMMON}[node.id]
        if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
            values = [value(x) for x in node.elts]
            return set(values) if isinstance(node, ast.Set) else values
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            return value(node.left) + value(node.right)
        raise RuntimeError('unsupported frozen constant expression')
    for node in ast.parse(source(path)).body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return value(node.value)
    raise RuntimeError('missing frozen assignment: ' + name)


require(set(forbidden['strict_s3']) == set(frozen_assignment(V + 's3_direct.py', 'FORBIDDEN')),
        'strict S3 exclusions differ from frozen original driver')
require(set(forbidden['assembly_old']) == set(frozen_assignment(V + 'qualify_assembly.py', 'OLD')),
        'assembly exclusions differ from frozen original driver')
groups = {'kernel_rank': kernel_group, 'actual_row_positive': row_group,
          'strong_physical_blocks': strong_group, 'actual_trace_f3_f4': trace_group,
          'direct_enough': direct_enough_group, 'direct_spectral': direct_spectral_group,
          'isotypic_certificate': isotypic_group, 'retained_exact_short': short_group,
          'independent_terminal': terminal_group}
per_root = []


def policy(unit_id, root, requires=(), group_refs=(), alt=None, role=None):
    sets = ['kernel_bypasses', 'strict_s3', 'assembly_old']
    if alt:
        sets.append(alt)
    rec = dict(id=unit_id, root=root, role=role or 'ORIGINAL_CONTRACT_ROOT_CANDIDATE',
               requires=list(requires), requires_groups=list(group_refs), forbidden_sets=sets,
               compiler_export_checked=False, proof_acceptance=False, original_unit_discharge=[])
    per_root.append(rec)
    return rec


policy('R2-01.01', strong, group_refs=['strong_physical_blocks'], role='RETROSPECTIVE_SUPPLEMENTAL_STRONG_ROOT').update(
    proves_positive_row_dimension=False, substitutable_by_source_isotypic_certificate=False)
policy('R2-01.02', rowpos, group_refs=['actual_row_positive'], role='RETROSPECTIVE_SUPPLEMENTAL_ACTUAL_POSITIVITY_ROOT').update(
    requires_f3_f4_trace_route=False)
policy('R2-01.03', kernel, group_refs=['kernel_rank'], role='RETROSPECTIVE_SUPPLEMENTAL_GENERIC_RANK_ROOT').update(
    requires_downstream_good_image_rank=False)

# Source-visible implementations for all original units; nine historical mappings
# are retained verbatim later in the disposition ledger.
implementation = {}
for unit in original:
    uid = unit['unit_id']
    candidate = candidate_by_id.get(uid)
    root = candidate['root'] if candidate else unit['planned_root']
    path = candidate['file'] if candidate else unit['planned_file']
    module = path[:-5].replace('/', '.')
    bind(root, module)
    implementation[uid] = dict(root=root, module=module, path=path)

for uid in ('S3.01', 'S3.02', 'S3.03', 'S3.04', 'S3.05', 'S3.06', 'S3.07'):
    policy(uid, implementation[uid]['root'], role='GENERIC_SUPPORT_OR_CONDITIONAL_ROOT')
policy('S3.08', implementation['S3.08']['root'],
       requires=[d('m47_actual_covariance_candidate', 'M47CovarianceReceipt')])
policy('S3.09', implementation['S3.09']['root'], requires=[rowpos], group_refs=['actual_row_positive'])

alternative_rows = [
    ('coverage-direct', 'S3.10::direct', 'direct_spectral', 'coverage_direct_alternative'),
    ('coverage-isotypic', 'S3.10::isotypic', 'isotypic_certificate', 'coverage_isotypic_alternative'),
    ('direct-enough', None, 'direct_enough', 'direct_enough_alternative')
]
receiving_chains = []
for alternative, coverage_id, supplier_group, exclusion in alternative_rows:
    enough_id, family_id, terminal_id = ('S3.11::' + alternative, 'S3.12::' + alternative, 'I333.S3.T::' + alternative)
    enough_root, family_root, terminal_root = (implementation[u]['root'] for u in (enough_id, family_id, terminal_id))
    required_groups = [supplier_group, 'actual_trace_f3_f4']
    if alternative == 'direct-enough':
        required_groups.append('actual_row_positive')
        enough_requires = []
    else:
        coverage_root = implementation[coverage_id]['root']
        if alternative == 'coverage-isotypic':
            required_groups.append('strong_physical_blocks')
        policy(coverage_id, coverage_root, group_refs=required_groups, alt=exclusion)
        enough_requires = [coverage_root, spectral_to_enough]
        if alternative == 'coverage-isotypic':
            enough_requires += [isotypic_to_spectral, block_tail]
    policy(enough_id, enough_root, requires=enough_requires, group_refs=required_groups, alt=exclusion)
    policy(family_id, family_root, requires=[enough_root, *enough_requires],
           group_refs=[*required_groups, 'retained_exact_short'], alt=exclusion)
    policy(terminal_id, terminal_root, requires=[enough_root, family_root, *enough_requires],
           group_refs=[*required_groups, 'retained_exact_short', 'independent_terminal'], alt=exclusion)
    receiving_chains.append(dict(alternative=alternative, coverage_unit=coverage_id,
        enough_root=enough_root, family_root=family_root, terminal_root=terminal_root,
        row_positivity_source='the same enough_root applied to the same D, projected with .2.1',
        short_normalization=CONT + 'm48_retained_normalization_candidate',
        long_receiver='Data.s3_integral_forms_long_of_row_pos',
        conditional_terminal_used=False, source_audit_only=True))

conditional = []
old_long = bind('Data.integral_forms_long', 'Zeta23Arithmetic.New.Endgame.LongForms')
for uid, hypothesis in [('I333.S3.C::coverage', 'forall P D, SourceSpectralCoverage D'),
                        ('I333.S3.C::direct-enough', 'forall P D, ExactEnough D')]:
    root = implementation[uid]['root']
    requires = [co('rh_of_star_supply'), co('star_of_exact_covolume'), co('short_family_of_enough'), short, old_long]
    if uid.endswith('::coverage'):
        requires += [implementation['I333.S3.C::direct-enough']['root'], spectral_to_enough]
    conditional.append(dict(id=uid, root=root, role='CONDITIONAL_RETAINED_SUPPORT',
        explicit_hypothesis=hypothesis, requires=requires, forbidden_sets=['kernel_bypasses'],
        old_long_allowed=True, independent_supplier_admitted=False, proof_acceptance=False,
        original_unit_discharge=[]))

policy_json = dict(
    schema='R3_S3_PROPOSED_PER_ROOT_DEPENDENCY_POLICY_V1', status='PROPOSED_SOURCE_AUDIT_ONLY',
    assigned_source_commit=BASE, assigned_source_tree=git('rev-parse', BASE + '^{tree}').decode().strip(),
    original_registry_modified=False, new_original_contracts=0, compiler_export_checked=False,
    proof_acceptance=False, independent_supplier_admitted=False,
    enforcement=dict(unit_of_reachability='one named root; never the union of roots',
        edges=['type', 'value', 'structural', 'instance'],
        required_origin_rule='each required declaration must be reachable from this root and declared by its exact bound module',
        source_rule='all required origin modules are pinned by commit/path/blob/SHA256 below; candidate repairs require separately bound successor evidence',
        root_rule='exact declared theorem root, module, proposition, binder signature and universe signature; no local substitute',
        origin_allowlist='reuse existing finite standard/project module policy without broadening',
        unresolved_references_allowed=0, allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
        forbidden_origin_prefixes=['Zeta23.RHReference.'], requires_enforcement_adapter=True,
        current_auditor_limit='qualify.py additional required_actual_inputs is a root-union name check and does not bind intermediate origins',
        not_a_receipt='this document has not been applied to any real compiler-exported closure'),
    forbidden_sets=forbidden,
    allowed_retained_s3_inputs=[short, CONT + 'm48_retained_normalization_candidate'],
    retained_s3_boundary='Allowed attributed arithmetic support for narrow S3; not evidence of strict independent M48',
    origin_bindings=bindings, required_groups=groups, per_root=per_root,
    conditional_retained_profiles=conditional, receiving_chains=receiving_chains,
    source_notes=[
        'The row-positive route requires F1/F2 and actual coordinates; it does not require the F3/F4 trace route.',
        'The actual trace route uses Filling.Fits.m21_positive_range, not Data.m21_rowdim_pos_candidate.',
        'Strong physical blocks retain irreducibility and inequivalence; SourceIsotypicCertificate cannot substitute for them.',
        'Strong blocks alone allow the empty structural family and do not establish positive row dimension.',
        'Strong proof imports M35PhysicalEnergy but does not require actual M42 half-energy or a M35 near-scalar metric theorem as values.',
        'Data.m42_actual_petersson_half_candidate is declared in M42M35Bridge; Data.m35_actual_lifted_energy in M35PhysicalEnergy.',
        'Conditional roots retain explicit premises and old Data.integral_forms_long; they are not independent terminal roots.'
    ])

# All requested fixture evidence is pinned without overwriting historical files.
fixture_spec = {}
expected_ns = 'Step4PR333Expected.'
for unit in original:
    uid = unit['unit_id']
    candidate = candidate_by_id.get(uid)
    if candidate:
        expected = candidate['expected']
        family = expected.split('.')[1] + 'Expected'
        fixture_spec[uid] = (family, expected, 'HISTORICAL_REGISTERED_EXPECTATION')
    elif uid == 'S3.08':
        fixture_spec[uid] = ('S3SourceCovarianceExpected', expected_ns + 'S3SourceCovariance.Covariance', 'PRE_CHANGE_SUPPLEMENTAL_LITERAL_EXPECTATION')
    elif uid == 'S3.09':
        fixture_spec[uid] = ('M42M47ActualFrameExpected', expected_ns + 'M42M47ActualFrame.S3RowPositive', 'EXISTING_TARGET_ALIAS_EXPECTATION; separate retrospective literal exists')
    elif uid == 'S3.10::direct':
        fixture_spec[uid] = ('M47DirectS3Expected', expected_ns + 'M47DirectS3.DirectSpectral', 'EXISTING_TARGET_ALIAS_EXPECTATION')
    elif uid == 'S3.10::isotypic':
        fixture_spec[uid] = ('M43ActualIsotypicExpected', expected_ns + 'M43ActualIsotypic.LiteralSupplier', 'EXISTING_TARGET_ALIAS_EXPECTATION')
    else:
        leaf = 'Enough' if uid.startswith('S3.11') else 'Family' if uid.startswith('S3.12') else 'Terminal'
        fixture_spec[uid] = ('S3DirectCompletionExpected', expected_ns + 'S3DirectCompletion.' + leaf, 'EXISTING_INDEPENDENT_LITERAL_EXPECTATION')

freezes = dict(candidates['expected_type_sources'])
freezes.update(S3SourceCovarianceExpected='92e8db3ddde9b1368395a4011213285b7ea5a628',
               S3DirectCompletionExpected='2a2fefd7b0aa678ae66842423dddef92f5ccf104')
fixture_evidence = {}
for family, expected, kind in fixture_spec.values():
    if family in fixture_evidence:
        continue
    path = V + 'expected/' + family + '.lean'
    evidence = identity(path)
    freeze = freezes.get(family)
    evidence.update(fixture_family=family, declared_freeze=freeze,
                    freeze_status='NO_HISTORICAL_FREEZE_CLAIM_IN_THIS_AUDIT' if not freeze else 'AUTHENTICATED_FROM_GIT_OBJECTS')
    if freeze:
        ancestor = subprocess.run(['git', '-C', str(REPO), 'merge-base', '--is-ancestor', freeze, BASE], capture_output=True)
        evidence.update(freeze_identity=identity(path, freeze), freeze_is_ancestor=ancestor.returncode == 0,
                        freeze_ancestor_exit_code=ancestor.returncode,
                        bytes_equal_to_freeze=source(path) == source(path, freeze))
        require(evidence['freeze_is_ancestor'] and evidence['bytes_equal_to_freeze'], 'fixture freeze failed: ' + family)
    fixture_evidence[family] = evidence

ledger_units = []
for unit in original:
    uid = unit['unit_id']
    mapping = implementation[uid]
    family, expected, kind = fixture_spec[uid]
    effective = route_by_id[uid]['effective_candidate_mappings']
    ledger_units.append(dict(unit_id=uid, original_contract=unit,
        original_contract_modified=False, source_observation='DECLARATION_PRESENT_AT_ASSIGNED_BASE',
        actual_root=mapping['root'], actual_module=mapping['module'],
        actual_source_identity=bindings[mapping['root']],
        historical_effective_candidate_mappings=effective,
        historical_effective_mapping_present=bool(effective),
        expected=expected, fixture_family=family, expectation_kind=kind,
        fixture_identity=fixture_evidence[family],
        lean_replay_by_this_audit='NOT_RUN', type_check_by_this_audit='NOT_RUN',
        closure_check_by_this_audit='NOT_RUN', binders_check_by_this_audit='NOT_RUN',
        repeat_by_this_audit='NOT_RUN', alternate_environment_by_this_audit='NOT_RUN',
        independent_dependency_rebuild_by_this_audit='NOT_RUN',
        independent_supplier_admitted=False, original_unit_discharge=[],
        disposition='ORIGINAL_STATUS_UNCHANGED; source audit only'))

retrospective = []
for rec in r2['roots']:
    if rec['scope'] in ('s3-actual', 's3-kernel-rank'):
        retrospective.append(dict(existing_registry_entry=rec, fixture_identity=identity(rec['fixture']),
            source_at_assignment=identity(rec['source']), original_unit_discharge=[],
            proof_acceptance=False, disposition='RETROSPECTIVE_CHECK_ONLY; not historical pre-candidate freeze'))
ledger = dict(schema='R3_S3_ORIGINAL_22_DISPOSITION_V1', source_commit=BASE,
    source_registry_identity=identity(V + 'CONTRACTS.json'),
    source_candidates_identity=identity(V + 'CANDIDATES.json'),
    source_routes_identity=identity(V + 'integration-20261209/UNIT_ROUTES.json'),
    frozen_total_contracts=186, original_s3_contracts=22, original_registry_modified=False,
    historical_effective_mapped_units=sum(bool(u['historical_effective_candidate_mappings']) for u in ledger_units),
    source_present_but_not_historically_effective_mapped_units=sum(not bool(u['historical_effective_candidate_mappings']) for u in ledger_units),
    original_unit_discharge=[], independent_supplier_admitted=False, proof_acceptance=False,
    units=ledger_units, retrospective_supplemental_expectations=retrospective,
    new_r3_actual_map_candidates='OUT_OF_THIS_ORIGINAL_22_LEDGER; separately uncompiled supplemental work',
    limitations=['Source presence does not establish elaboration or proof validity.',
                 'No new compilation, actual closure, controls, repeat or alternate-environment claim is made by this ledger.',
                 'Fixture bytes/ancestor checks are static provenance authentication only.'])

schema = {
    '$schema': 'https://json-schema.org/draft/2020-12/schema',
    'title': 'R3 S3 proposed policy (source audit only)', 'type': 'object',
    'required': ['schema','status','assigned_source_commit','origin_bindings','required_groups','per_root',
                 'conditional_retained_profiles','forbidden_sets','compiler_export_checked','proof_acceptance',
                 'independent_supplier_admitted','original_registry_modified'],
    'properties': {
        'schema': {'const': 'R3_S3_PROPOSED_PER_ROOT_DEPENDENCY_POLICY_V1'},
        'status': {'const': 'PROPOSED_SOURCE_AUDIT_ONLY'},
        'assigned_source_commit': {'type': 'string', 'pattern': '^[0-9a-f]{40}$'},
        'compiler_export_checked': {'const': False}, 'proof_acceptance': {'const': False},
        'independent_supplier_admitted': {'const': False}, 'original_registry_modified': {'const': False},
        'origin_bindings': {'type':'object','additionalProperties': {'$ref':'#/$defs/binding'}},
        'required_groups': {'type':'object','additionalProperties': {'$ref':'#/$defs/names'}},
        'forbidden_sets': {'type':'object','additionalProperties': {'$ref':'#/$defs/names'}},
        'per_root': {'type':'array','minItems':23,'maxItems':23,'items':{'$ref':'#/$defs/root'}},
        'conditional_retained_profiles': {'type':'array','minItems':2,'maxItems':2,'items':{'$ref':'#/$defs/root'}}
    },
    '$defs': {
        'names': {'type':'array','items':{'type':'string'},'uniqueItems':True},
        'binding': {'type':'object','required':['module','path','source_commit','blob','sha256','declaration_line'],
            'properties': {'module':{'type':'string'},'path':{'type':'string'},
                'source_commit':{'type':'string','pattern':'^[0-9a-f]{40}$'},
                'blob':{'type':'string','pattern':'^[0-9a-f]{40}$'},
                'sha256':{'type':'string','pattern':'^[0-9a-f]{64}$'},
                'declaration_line':{'type':'integer','minimum':1}}},
        'root': {'type':'object','required':['id','root','role','requires','forbidden_sets','proof_acceptance','original_unit_discharge'],
            'properties': {'id':{'type':'string'},'root':{'type':'string'},'role':{'type':'string'},
                'requires':{'$ref':'#/$defs/names'},'requires_groups':{'$ref':'#/$defs/names'},
                'forbidden_sets':{'$ref':'#/$defs/names'},'proof_acceptance':{'const':False},
                'original_unit_discharge':{'const':[]}}}
    }
}
jsonschema.Draft202012Validator.check_schema(schema)
jsonschema.validate(policy_json, schema)

# Cross-reference diagnostics: validates the proposal, not its satisfaction.
all_policies = [*per_root, *conditional]
require(len({p['id'] for p in all_policies}) == 25, 'duplicate policy ids')
require(len({p['root'] for p in all_policies}) == 25, 'duplicate policy roots')
require({u['unit_id'] for u in original} == {p['id'] for p in all_policies if not p['id'].startswith('R2-')}, 'original coverage mismatch')
for p in all_policies:
    require(p['root'] in bindings, 'unbound root')
    effective_required = set(p['requires'])
    for group in p.get('requires_groups', []):
        require(group in groups, 'unbound group')
        effective_required.update(groups[group])
    for name in effective_required:
        require(name in bindings, 'unbound required name: ' + name)
    exclusions = set()
    for group in p['forbidden_sets']:
        require(group in forbidden, 'unbound forbidden set')
        exclusions.update(forbidden[group])
    require(not (effective_required & exclusions), 'required/forbidden collision: ' + p['id'])
    require(p['root'] not in exclusions, 'root forbidden by its own profile')
    p['expanded_required_reachable_declarations'] = sorted(effective_required)
    p['expanded_forbidden_declarations'] = sorted(exclusions)
require(len(retrospective) == 3, 'retrospective census mismatch')
require(ledger['historical_effective_mapped_units'] == 9, 'historical route census mismatch')
require(ledger['source_present_but_not_historically_effective_mapped_units'] == 13, 'historical unmapped census mismatch')
require('m47_good_image_rank' not in ' '.join(kernel_group), 'downstream helper incorrectly required by kernel root')
require('Data.m21_rowdim_pos_candidate' not in trace_group, 'incorrect actual trace dependency')
jsonschema.validate(policy_json, schema)

save('proposed_s3_dependency_policy.schema.json', schema)
save('proposed_s3_dependency_policy.json', policy_json)
save('original_22_unit_disposition.json', ledger)
save('source_policy_validation.json', dict(
    schema='R3_S3_SOURCE_POLICY_DIAGNOSTICS_V1', status='PASS_SOURCE_SCHEMA_AND_CENSUS_ONLY',
    source_commit=BASE, policy_schema_valid=True, original_s3_units=22, retrospective_roots=3,
    proposed_strict_profiles=len(per_root), separate_conditional_profiles=len(conditional),
    bound_declarations=len(bindings), authenticated_fixture_freezes=sum(bool(x['declared_freeze']) for x in fixture_evidence.values()),
    source_files_modified=False, frozen_registries_modified=False, actual_compiler_graph_checked=False,
    lean_commands_executed=0, proof_acceptance=False, independent_supplier_admitted=False,
    validations=['JSON Schema Draft 2020-12', '25 unique bound policy roots', 'exact original 22-unit coverage',
                 'all required/group references bound', 'no required/forbidden collisions',
                 'all declaration paths/blobs/hashes resolved at assigned base', 'known fixture ancestor and byte identity',
                 'historical route census 9 mapped / 13 unmapped', 'conditional profiles separate from strict cuts',
                 'strict_s3 exclusions equal frozen s3_direct.FORBIDDEN', 'assembly_old exclusions equal frozen qualify_assembly.OLD']))

table = ['# Original 22 S3 units — source-audit disposition', '',
    f'Assigned base: `{BASE}`. Frozen original registry remains unchanged. This table is a source inventory; this audit ran no Lean replay or actual closure qualification.', '',
    '| Unit | Frozen role | Actual root (S3 namespace) | Actual module | Frozen proof status | Effective mapping | Audit disposition |',
    '|---|---|---|---|---|---|---|']
for u in ledger_units:
    table.append('| ' + ' | '.join([u['unit_id'], u['original_contract']['role'],
        '`' + u['actual_root'].removeprefix(S3) + '`',
        '`' + u['actual_module'].removeprefix(ARITH) + '`', u['original_contract']['proof_status'],
        'yes' if u['historical_effective_mapping_present'] else 'no', 'source present; qualification NOT_RUN']) + ' |')
table += ['', '## Fixture and policy boundary', '',
    'The JSON ledger retains each complete original contract row, exact source identities, historical effective mappings, expectation identities, and static fixture provenance checks. Nine original units have historical effective mappings; the other thirteen have source declarations but no mapping in that historical routing file.', '',
    'The three R2 S3 expectations are separate retrospective supplements for existing roots. They do not increase the original 22-unit census or create new original proof claims.', '',
    'The two conditional receiving roots retain explicit supplier premises and historical long-form support. The three independent terminal candidates instead pass their own enough-forms row-positivity witness into the reconstructed long-form receiver.', '',
    'All three exact-family variants retain the explicitly allowed and attributed `Data.short_forms` normalization input. This narrow S3 allowance does not establish strict independent M48.', '']
(OUT / 'original_22_unit_disposition.md').write_text('\n'.join(table))
print(json.dumps(dict(status='PASS_SOURCE_SCHEMA_AND_CENSUS_ONLY', original_units=22,
    retrospective_roots=3, proposed_strict_profiles=len(per_root), conditional_profiles=len(conditional),
    bound_declarations=len(bindings), authenticated_fixture_freezes=sum(bool(x['declared_freeze']) for x in fixture_evidence.values()),
    lean_commands_executed=0, proof_acceptance=False), indent=2))
