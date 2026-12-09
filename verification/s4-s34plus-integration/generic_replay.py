"""Bounded local generic qualification with authenticated read-only package reuse.

Every project object is rebuilt in an initially absent directory. This is a
local source-tuple replay, not a claim that hosted CI or fresh cache acquisition
has run. The caller supplies the source commit separately from any working tree.
"""
import argparse
import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
COMPILER_SHA = 'bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
COMPILER_COMMIT = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
ML_MANIFEST_SHA = '6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147'
FIXTURE_SHA = '9685c875d19fdf3b3027893643f2e70c0bce09bcea82e6a35437fc77fef6e116'
FIXTURE_FREEZE = 'f1dfeb2428a079a42f33edccc2e569dda79dc428'
CANONICAL_MANIFEST = 'verification/opica-native-terminal/MATHLIB_MANIFEST.json'
CANONICAL_MANIFEST_BLOB = '4fb97032cff9044f1ad40f17668f4fcb8ec6d2c7'
PREFIX = 'Zeta23.Step4Compression.Common.'
MODULES = [PREFIX + name for name in ('ValuationPivotMatrix', 'ValuationQuotientPivots', 'PivotDeterminantPrice')]
ROWS = [
    ('exists_irredundant_integral_span_mod', 'Irredundant', MODULES[1]),
    ('exists_quotient_pivot_matrix', 'QuotientMatrix', MODULES[1]),
    ('integral_span_recombination_matrix', 'Recombination', MODULES[1]),
    ('exists_quotient_pivot_recombination_matrix', 'QuotientRecombination', MODULES[1]),
    ('norm_map_pow_eq_exp_price', 'PowerPrice', MODULES[2]),
    ('integral_span_clearing_matrix_price', 'ClearingPrice', MODULES[2]),
    ('integral_span_clearing_matrix_pow_price', 'ClearingPowerPrice', MODULES[2]),
    ('exists_quotient_pivot_matrix_pow_price', 'QuotientPowerPrice', MODULES[2]),
    ('integral_span_recombination_matrix_price', 'RecombinationPrice', MODULES[2]),
]
ROOTS = [(PREFIX + name, module) for name, _, module in ROWS]
HELPERS = {
    'Step4Closure.lean': 'da60be30a33363cf6d116c7e1dcf50b91a337ce4',
    'closure_successor.py': '660fdd83f6673883c2fc8c7831f2084ad2bbd853',
    'intake_successor.py': '8ea706a61322051ea0aed725df20e862716cda11',
    'intake_gate.py': 'e738732a20f9ed531155f09082520ddc26e30fe2',
    'm36_policy.py': 'b64ded2ba1b3d9295cef33c1347ba12256b1f3e5',
}
CHANNELS = ('type_refs', 'value_refs', 'structural_refs', 'instance_refs')
KINDS = {'AXIOM', 'DEFINITION', 'THEOREM', 'OPAQUE', 'QUOTIENT', 'INDUCTIVE', 'CONSTRUCTOR', 'RECURSOR'}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
STANDARD = {'Init', 'Lean', 'Std', 'Mathlib', 'Aesop', 'Batteries', 'Qq', 'Plausible',
            'ProofWidgets', 'LeanSearchClient', 'ImportGraph', 'Cli', 'Lake'}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

def package_inventory(manifest):
    """Reject omitted, additional, duplicate or unpinned package records."""
    entries = manifest.get('packages')
    require(isinstance(entries, list) and bool(entries), 'missing package inventory')
    result = {}
    for package in entries:
        require(isinstance(package, dict) and package.get('type') == 'git', 'non-git package record')
        name, revision = package.get('name'), package.get('rev')
        require(isinstance(name, str) and name and name not in result, 'duplicate or missing package name')
        require(isinstance(revision, str) and len(revision) == 40, 'missing pinned package revision')
        result[name] = revision
    return result

def validate_package_inventory(manifest, canonical):
    got, wanted = package_inventory(manifest), package_inventory(canonical)
    require(got == wanted, 'package inventory differs from frozen canonical manifest')
    return wanted

def validate_graph(graph, roots=ROOTS, allowed_modules=MODULES):
    """Same closed-edge policy with explicit dependency-module permission.

    ValuationPivotMatrix is an authenticated dependency, not an added root.
    No other project module is admitted merely because its namespace matches.
    """
    nodes, edges = {}, dict.fromkeys(CHANNELS, 0)
    with graph.open() as stream:
        for line in stream:
            row = json.loads(line)
            if 'schema' in row:
                require(row == {'schema': 'STEP4_DEPENDENCY_CLOSURE_V1', 'count': len(nodes),
                                'roots': [list(pair) for pair in roots]}, 'closure denominator or roots differ')
                require(not stream.read(1), 'records after terminator')
                break
            name, origin = row['name'], row['module']
            require(name and name not in nodes, 'missing or duplicate declaration ' + name)
            require(row['kind'] in KINDS, 'unknown declaration kind ' + name)
            require(row['kind'] != 'AXIOM' or name in ALLOWED_AXIOMS, 'unapproved axiom ' + name)
            require(origin in allowed_modules or origin.split('.', 1)[0] in STANDARD,
                    'unapproved origin ' + origin)
            for channel in CHANNELS:
                refs = row[channel]
                require(isinstance(refs, list) and all(isinstance(n, str) and n for n in refs)
                        and refs == sorted(set(refs)), 'invalid channel ' + channel)
                edges[channel] += len(refs)
            regular = set(row['type_refs']) | set(row['value_refs']) | set(row['structural_refs'])
            require(set(row['instance_refs']) <= regular, 'instance refs outside expression closure ' + name)
            nodes[name] = (origin, row['kind'], regular)
        else:
            raise ValueError('missing closure terminator')
    reached, receipts = set(), []
    for root, origin in roots:
        require(root in nodes and nodes[root][:2] == (origin, 'THEOREM'), 'wrong root/origin ' + root)
        scope, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in scope:
                continue
            require(name in nodes, 'open dependency edge ' + name)
            scope.add(name)
            pending.extend(nodes[name][2] - scope)
        reached.update(scope)
        receipts.append({'name': root, 'module': origin, 'declarations': len(scope)})
    require(len(reached) == len(nodes), 'unrequested declarations')
    return {'declarations': len(nodes), 'roots': receipts, 'edges': edges,
            'sha256': digest(graph), 'allowed_project_modules': list(allowed_modules),
            'project_declarations': sorted(name for name, (origin, _, _) in nodes.items()
                                           if origin in allowed_modules)}

BINDERS = r'''
open Lean Elab Command Meta
private partial def genericCompareBinders (actual wanted : Expr) : MetaM Nat := do
  let a ← Meta.whnf actual
  let w ← Meta.whnf wanted
  match a, w with
  | .forallE nm da ba bia, .forallE _ dw bw biw =>
    unless bia == biw do throwError "GENERIC_BINDER_MISMATCH"
    unless ← Meta.isDefEq da dw do throwError "GENERIC_BINDER_DOMAIN_MISMATCH"
    Meta.withLocalDecl nm bia da fun v => do
      let n ← genericCompareBinders (ba.instantiate1 v) (bw.instantiate1 v)
      return n + 1
  | .forallE .., _ => throwError "GENERIC_BINDER_ARITY_MISMATCH"
  | _, .forallE .. => throwError "GENERIC_BINDER_ARITY_MISMATCH"
  | _, _ =>
    unless ← Meta.isDefEq a w do throwError "GENERIC_RESULT_MISMATCH"
    return 0
'''

def binder_check(root, expected):
    return f'''
run_cmd Lean.Elab.Command.liftTermElabM do
  let c ← getConstInfo `{root}
  let e ← getConstInfo `{expected}
  unless c.numLevelParams == e.numLevelParams do throwError "GENERIC_UNIVERSE_MISMATCH"
  let levels := (List.range c.numLevelParams).map fun i =>
    Level.param (Name.num (Name.mkSimple "genericRigidUniverse") i)
  let actual ← Meta.inferType (mkConst `{root} levels)
  let n ← genericCompareBinders actual (mkConst `{expected} levels)
  logInfo m!"GENERIC_BINDER_SIGNATURE_PASS {root} {{n}}"
'''

def qualify(repo, commit, work, out, support_path, fresh_kernel, lean, cache, fixture_path):
    LEAN, CACHE = lean.resolve(), cache.resolve()
    require(not work.exists() and not out.exists(), 'work and output must be absent')
    work.mkdir(parents=True)
    out.mkdir(parents=True)
    commands = []
    state = {'status': 'RUNNING', 'scope': 'NINE_GENERIC_AND_THREE_COMPATIBILITY_SUPPORT_ROOTS', 'source_commit': commit,
             'source_checkout': str(repo), 'optimized_python': not __debug__,
             'original_contract_discharge': [], 'supplier_promotions': 0,
             'arithmetic_qualified': False, 'alternate_kernel': 'NOT_RUN'}
    save(out / 'receipt.json', state)
    env = os.environ.copy()
    env.update({'LEAN_NUM_THREADS': '2', 'LEAN_ABORT_ON_PANIC': '1', 'GIT_NO_LAZY_FETCH': '1',
                'PYTHONDONTWRITEBYTECODE': '1', 'LAKE_ARTIFACT_CACHE': 'false'})
    env['PATH'] = str(LEAN.parent) + os.pathsep + env['PATH']
    temp = work / 'tmp'
    temp.mkdir()
    env['TMPDIR'] = str(temp)
    (work / 'lean-toolchain').write_text('leanprover/lean4:v4.35.0\n')

    def run(tag, args, environment=None, reject=None, timeout=600):
        log = out / (tag + '.log')
        print('START', tag, flush=True)
        start = time.monotonic()
        with log.open('wb') as stream:
            try:
                done = subprocess.run(list(map(str, args)), cwd=work, env=environment or env,
                    stdout=stream, stderr=subprocess.STDOUT, timeout=timeout)
                code, timed_out = done.returncode, False
            except subprocess.TimeoutExpired:
                code, timed_out = 124, True
        commands.append({'tag': tag, 'argv': list(map(str, args)), 'cwd': str(work), 'exit_code': code,
                         'timeout_seconds': timeout, 'timed_out': timed_out,
                         'elapsed_seconds': time.monotonic() - start, 'log_sha256': digest(log)})
        save(out / 'commands.json', commands)
        text = log.read_text(errors='replace')
        if reject is None:
            require(code == 0, tag + ' failed:\n' + text[-10000:])
        else:
            require(code != 0 and reject in text, tag + ' wrong rejection:\n' + text[-10000:])
        print('PASS', tag, flush=True)
        return text

    try:
        def git(*args):
            return subprocess.check_output(['git', '-C', str(repo), *args], env=env)
        working_tuple = commit == 'WORKING_TUPLE'
        local_head = git('rev-parse', 'HEAD').decode().strip()
        if not working_tuple:
            require(git('rev-parse', commit).decode().strip() == commit, 'source commit unavailable')
        inventory = {}
        source_paths = [m.replace('.', '/') + '.lean' for m in MODULES] + [support_path]
        source_paths += ['verification/step4-pr333/' + name for name in HELPERS]
        compatibility_inputs = {
            'QuotientCompatibilityExpected.lean': repo / 'verification/s4-s34plus-integration/expected/QuotientCompatibilityExpected.lean',
            'ValuationQuotientCompatibility.lean': repo / 'Zeta23/Step4Compression/Common/ValuationQuotientCompatibility.lean',
            'QuotientCompatibilityChecks.lean': repo / 'verification/s4-s34plus-integration/QuotientCompatibilityChecks.lean',
        }
        source_paths += [str(path.relative_to(repo)) for path in compatibility_inputs.values()]
        source_paths += ['verification/s4-s34plus-integration/expected/S4GenericExpected.lean',
                         'verification/opica-native-terminal/checker-preflight.sh', CANONICAL_MANIFEST]
        for path in source_paths:
            data = (repo / path).read_bytes()
            if not working_tuple:
                require(data == git('show', commit + ':' + path), 'source differs from supplied commit: ' + path)
            inventory[path] = {'sha256': digest(repo / path), 'git_blob': blob(data)}
        for name, expected_blob in HELPERS.items():
            require(inventory['verification/step4-pr333/' + name]['git_blob'] == expected_blob,
                    'changed audited helper: ' + name)
        require(inventory[CANONICAL_MANIFEST]['git_blob'] == CANONICAL_MANIFEST_BLOB,
                'canonical dependency manifest changed')
        canonical_manifest = json.loads((repo / CANONICAL_MANIFEST).read_text())
        cache_manifest = json.loads((CACHE / 'lake-manifest.json').read_text())
        expected_packages = validate_package_inventory(cache_manifest, canonical_manifest)
        helper_dir = repo / 'verification/step4-pr333'
        sys.path.insert(0, str(helper_dir))
        from intake_successor import challenge, MARKER
        from m36_policy import parse_axiom_report
        require(digest(fixture_path) == FIXTURE_SHA, 'literal fixture drift')
        fixture = fixture_path.read_bytes()
        require(fixture == (repo / 'verification/s4-s34plus-integration/expected/S4GenericExpected.lean').read_bytes(),
                'external fixture differs from committed fixture path')
        require('import Zeta23' not in fixture.decode(), 'fixture imports candidate')
        require(digest(LEAN) == COMPILER_SHA, 'compiler bytes changed')
        version = run('compiler', [LEAN, '--version'], timeout=30)
        require('4.35.0' in version and COMPILER_COMMIT in version, 'compiler epoch mismatch')
        ml = CACHE / '.lake/packages/mathlib'
        require(digest(ml / 'lake-manifest.json') == ML_MANIFEST_SHA, 'Mathlib manifest changed')
        packages = []
        for package in canonical_manifest['packages']:
            root = CACHE / '.lake/packages' / package['name']
            actual = run('package-' + package['name'], ['git', '-C', root, 'rev-parse', 'HEAD'], timeout=30).strip()
            require(actual == package['rev'], 'package pin mismatch: ' + package['name'])
            dirty = run('package-clean-' + package['name'], ['git', '-C', root, 'diff', '--name-only', 'HEAD'], timeout=30)
            require(not dirty.strip(), 'modified tracked package source: ' + package['name'])
            packages.append({'name': package['name'], 'revision': actual, 'source': str(root),
                             'objects': str(root / '.lake/build/lib/lean')})
        require(next(p['revision'] for p in packages if p['name'] == 'mathlib') == MATHLIB, 'Mathlib pin mismatch')
        stage, objects = work / 'source', work / 'objects'
        stage.mkdir()
        objects.mkdir()
        compile_env = env.copy()
        compile_env['LEAN_PATH'] = os.pathsep.join([str(objects)] + [p['objects'] for p in packages])
        state.update({'source_tree': None if working_tuple else git('rev-parse', commit + '^{tree}').decode().strip(),
                      'source_binding_status': 'WORKING_BYTES_AWAITING_PUBLISHED_BINDING' if working_tuple else 'EXACT_COMMIT',
                      'local_head_observed_not_acceptance': local_head, 'fixture_freeze': FIXTURE_FREEZE,
                      'source_inventory': inventory, 'fixture_sha256': FIXTURE_SHA,
                      'fixture_git_blob': blob(fixture), 'runner_sha256': digest(Path(__file__)),
                      'compiler': version.strip(), 'compiler_sha256': digest(LEAN),
                      'mathlib': MATHLIB, 'mathlib_manifest_sha256': ML_MANIFEST_SHA,
                      'packages': packages, 'cache_reuse': 'READ_ONLY_SOURCE_PINS_VERIFIED',
                      'canonical_manifest_blob': CANONICAL_MANIFEST_BLOB,
                      'canonical_package_inventory': expected_packages,
                      'cache_object_attestation': 'Inherited dependency objects were not freshly downloaded or rebuilt',
                      'lean_path': compile_env['LEAN_PATH'], 'inherited_project_objects': 0})
        save(out / 'receipt.json', state)

        def compile_source(module, data, tag):
            path = stage / (module.replace('.', '/') + '.lean')
            obj = objects / (module.replace('.', '/') + '.olean')
            path.parent.mkdir(parents=True, exist_ok=True)
            obj.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            require(not obj.exists(), 'inherited project object: ' + module)
            run(tag, [LEAN, '--tstack=400000', '-DrelaxedAutoImplicit=false', '-DmaxHeartbeats=800000',
                      '--root=' + str(stage), '-o', obj, path], compile_env)
            require(obj.exists(), 'missing new object: ' + module)
        compile_source('S4GenericExpected', fixture, 'compile-independent-fixture')
        for module in MODULES:
            compile_source(module, (repo / (module.replace('.', '/') + '.lean')).read_bytes(),
                           'compile-' + module.rsplit('.', 1)[-1])
        if compatibility_inputs:
            compat_module = PREFIX + 'ValuationQuotientCompatibility'
            compat_paths = ['QuotientCompatibilityExpected.lean', 'ValuationQuotientCompatibility.lean',
                            'QuotientCompatibilityChecks.lean']
            state['compatibility_inputs'] = {name: {'path': str(compatibility_inputs[name].relative_to(repo)),
                'sha256': digest(compatibility_inputs[name]),
                'git_blob': blob(compatibility_inputs[name].read_bytes())} for name in compat_paths}
            require(state['compatibility_inputs']['QuotientCompatibilityExpected.lean']['git_blob'] ==
                    'bbb7dfec7762b4485168f14393fe5564a58dea03', 'compatibility fixture drift')
            save(out / 'receipt.json', state)
            try:
                compile_source('QuotientCompatibilityExpected',
                    compatibility_inputs['QuotientCompatibilityExpected.lean'].read_bytes(),
                    'compile-compatibility-fixture')
                compile_source(compat_module,
                    compatibility_inputs['ValuationQuotientCompatibility.lean'].read_bytes(),
                    'compile-compatibility-module')
                compile_source('QuotientCompatibilityChecks',
                    compatibility_inputs['QuotientCompatibilityChecks.lean'].read_bytes(),
                    'compile-compatibility-consumers')
                compat_text = 'import Lean\nimport QuotientCompatibilityChecks\n' + BINDERS
                compat_names = [('exists_irredundant_span_modulo', 'Extraction'),
                                ('independent_of_irredundant_span_modulo', 'Independence'),
                                ('exists_irredundant_quotient_pivot_matrix', 'ScalarMatrix')]
                for name, expected in compat_names:
                    root = PREFIX + name
                    target = 'S4S34PlusIntegrationExpected.QuotientCompatibility.' + expected
                    compat_text += challenge(root, target) + binder_check(root, target)
                    compat_text += '\n#print axioms ' + root + '\n'
                compat_probe = out / 'CompatibilityExact.lean'
                compat_probe.write_text(compat_text)
                compat_log = run('compatibility-types-binders-axioms', [LEAN, compat_probe], compile_env)
                require(compat_log.count(MARKER) == 3 and compat_log.count('GENERIC_BINDER_SIGNATURE_PASS ') == 3,
                        'compatibility marker denominator mismatch')
                compat_axioms = {PREFIX + name: parse_axiom_report(PREFIX + name, compat_log)
                                 for name, _ in compat_names}
                require(all(value is not None for value in compat_axioms.values()), 'compatibility axiom failure')
                state['compatibility'] = {'status': 'STOCK_EXACT_AXIOMS_PASS_CLOSURE_PENDING', 'stock': 'PASS', 'exact_types': 'PASS',
                                          'binders': 'PASS', 'axioms': compat_axioms, 'closure': 'PENDING'}
            except Exception:
                state['compatibility'] = {'status': 'FAILED', 'failure': traceback.format_exc()}
                print('COMPATIBILITY_FAILED', state['compatibility']['failure'], flush=True)
            save(out / 'receipt.json', state)
        compile_source('GenericSupportChecks', (repo / support_path).read_bytes(), 'compile-literal-consumers')
        state['stock'] = 'PASS_THREE_GENERIC_MODULES_AND_LITERAL_CONSUMERS'
        save(out / 'receipt.json', state)
        text = 'import Lean\nimport ' + MODULES[-1] + '\nimport S4GenericExpected\n' + BINDERS
        for name, expected, _ in ROWS:
            root, target = PREFIX + name, 'S4GenericExpected.' + expected
            text += '\nexample : ' + target + ' := @' + root + '\n'
            text += challenge(root, target) + binder_check(root, target)
            text += '\nset_option pp.universes false\n#print axioms ' + root + '\n'
        probe = out / 'ExactTypes.lean'
        probe.write_text(text)
        log = run('exact-types-binders-axioms', [LEAN, '--tstack=400000', probe], compile_env)
        require(log.count(MARKER) == len(ROWS) and log.count('GENERIC_BINDER_SIGNATURE_PASS ') == len(ROWS),
                'exact-type/binder marker denominator mismatch')
        axioms = {root: parse_axiom_report(root, log) for root, _ in ROOTS}
        require(all(value is not None for value in axioms.values()), 'missing or forbidden axiom report')
        state.update({'exact_types': 'PASS', 'binder_signatures': 'PASS', 'axioms': axioms})
        save(out / 'receipt.json', state)
        base = 'import Lean\n' + BINDERS + '''
namespace GenericControl
def Expected : Prop := ∀ n : Nat, n = n
def Wrong : Prop := False
theorem good (n : Nat) : n = n := rfl
theorem implicitArg {n : Nat} : n = n := rfl
end GenericControl
'''
        for label, root, target, reject in [
            ('positive', 'GenericControl.good', 'GenericControl.Expected', None),
            ('wrong-type', 'GenericControl.good', 'GenericControl.Wrong', 'M27 exact elaborated type mismatch'),
            ('implicit-binder', 'GenericControl.implicitArg', 'GenericControl.Expected', 'GENERIC_BINDER_MISMATCH')]:
            control = out / (label + '.lean')
            control.write_text(base + challenge(root, target) + binder_check(root, target))
            run(label + '-control', [LEAN, control], compile_env, reject=reject, timeout=60)
        compile_source('Step4Closure', (helper_dir / 'Step4Closure.lean').read_bytes(), 'compile-closure-extractor')
        if state.get('compatibility', {}).get('stock') == 'PASS':
            c_roots = [(PREFIX + name, compat_module) for name, _ in compat_names]
            c_graph, c_driver = out / 'compatibility-closure.jsonl', out / 'CompatibilityClosure.lean'
            c_driver.write_text('import Step4Closure\nimport ' + compat_module +
                '\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n'
                '  Step4Closure.exportClosure #[\n' +
                ',\n'.join('    (`' + root + ', `' + origin + ')' for root, origin in c_roots) +
                '\n  ] ' + json.dumps(str(c_graph)) + '\n')
            try:
                run('compatibility-four-channel-closure', [LEAN, '--tstack=400000', c_driver], compile_env, timeout=900)
                state['compatibility']['closure'] = validate_graph(c_graph, c_roots, [*MODULES, compat_module])
                state['compatibility']['status'] = 'PASS_STOCK_EXACT_BINDERS_AXIOMS_CLOSURE'
                with c_graph.open('rb') as src, gzip.open(str(c_graph) + '.gz', 'wb') as dst:
                    shutil.copyfileobj(src, dst)
                c_graph.unlink()
            except Exception:
                state['compatibility']['closure'] = 'FAILED_OR_BLOCKED'
                state['compatibility']['status'] = 'FAILED_OR_BLOCKED_CLOSURE'
                state['compatibility']['closure_failure'] = traceback.format_exc()
            save(out / 'receipt.json', state)
        graph, driver = out / 'dependency-closure.jsonl', out / 'Closure.lean'
        driver.write_text('import Step4Closure\nimport ' + MODULES[-1] +
            '\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\nrun_cmd do\n'
            '  Step4Closure.exportClosure #[\n' +
            ',\n'.join('    (`' + root + ', `' + origin + ')' for root, origin in ROOTS) +
            '\n  ] ' + json.dumps(str(graph)) + '\n')
        run('actual-four-channel-closure', [LEAN, '--tstack=400000', driver], compile_env, timeout=900)
        closure = validate_graph(graph)
        state['closure'] = closure
        save(out / 'receipt.json', state)
        rows = [json.loads(line) for line in graph.read_text().splitlines()]
        controls, mutation = [], out / 'RejectedClosureControl.jsonl'

        def reject_graph(label, altered):
            mutation.write_text(''.join(json.dumps(row, sort_keys=True) + '\n' for row in altered))
            try:
                validate_graph(mutation)
            except (ValueError, KeyError) as error:
                controls.append({'name': label, 'rejected': True, 'reason': str(error), 'sha256': digest(mutation)})
            else:
                raise ValueError('accepted closure mutation: ' + label)
        for channel in CHANNELS:
            changed = copy.deepcopy(rows)
            del changed[0][channel]
            reject_graph('missing-' + channel, changed)
        changed = copy.deepcopy(rows)
        changed[0]['kind'] = 'AXIOM'
        reject_graph('unapproved-axiom', changed)
        changed = copy.deepcopy(rows)
        changed[0]['module'] = 'Unapproved.Source'
        reject_graph('unapproved-origin', changed)
        changed = copy.deepcopy(rows)
        changed[0]['value_refs'] = sorted(set(changed[0]['value_refs']) | {'Unresolved.Dependency'})
        reject_graph('unresolved-edge', changed)
        save(out / 'closure-negative-controls.json', controls)
        require(parse_axiom_report(ROOTS[0][0], "'" + ROOTS[0][0] + "' depends on axioms: [sorryAx]\n") is None,
                'axiom parser accepts sorryAx')
        state['negative_controls'] = 'PASS'
        with graph.open('rb') as src, gzip.open(str(graph) + '.gz', 'wb') as dst:
            shutil.copyfileobj(src, dst)
        graph.unlink()
        mutation.unlink()
        save(out / 'receipt.json', state)
        state['canonical_status'] = 'PASS_STOCK_EXACT_BINDERS_AXIOMS_CLOSURE'
        if fresh_kernel:
            state['fresh_kernel'] = {}
            for module in ['GenericSupportChecks', 'QuotientCompatibilityChecks']:
                if module == 'QuotientCompatibilityChecks' and state.get('compatibility', {}).get('stock') != 'PASS':
                    state['fresh_kernel'][module] = 'NOT_RUN_COMPATIBILITY_STOCK_FAILED'
                    continue
                try:
                    run('fresh-kernel-' + module, [LEAN.parent / 'leanchecker', '--fresh', '--verbose', module],
                        compile_env, timeout=900)
                    state['fresh_kernel'][module] = 'PASS'
                except Exception:
                    state['fresh_kernel'][module] = 'FAILED_OR_BLOCKED'
                    state['fresh_kernel_failure_' + module] = traceback.format_exc()
                save(out / 'receipt.json', state)
        else:
            state['fresh_kernel'] = 'NOT_RUN'
        preflight = repo / 'verification/opica-native-terminal/checker-preflight.sh'
        try:
            run('alternate-checker-preflight', ['bash', preflight, out / 'alternate-preflight'], timeout=120)
            state['alternate_preflight'] = 'PASS'
            state['alternate_kernel'] = 'NOT_RUN_CANDIDATE_COMPARATOR_NOT_IN_THIS_RUNNER'
        except Exception:
            state['alternate_preflight'] = 'BLOCKED_OR_FAILED'
            state['alternate_kernel'] = 'NOT_RUN_PREFLIGHT_FAILED'
            state['alternate_preflight_failure'] = traceback.format_exc()
        for path, hashes in inventory.items():
            require(digest(repo / path) == hashes['sha256'], 'source changed during replay: ' + path)
        require(digest(fixture_path) == FIXTURE_SHA, 'independent fixture changed during replay')
        state['all_canonical_and_compatibility_bytes_stable'] = True
        state['objects'] = {str(path.relative_to(objects)): digest(path) for path in objects.rglob('*') if path.is_file()}
        require(state.get('compatibility', {}).get('status') == 'PASS_STOCK_EXACT_BINDERS_AXIOMS_CLOSURE',
                'canonical support passed but compatibility qualification did not pass')
        if fresh_kernel:
            require(all(value == 'PASS' for value in state['fresh_kernel'].values()),
                    'fresh kernel did not pass for both consumer modules')
        state['status'] = 'PASS_LOCAL_STOCK_EXACT_CLOSURE' + ('_FRESH' if fresh_kernel else '')
        save(out / 'receipt.json', state)
        print(json.dumps({'status': state['status'], 'roots': len(ROOTS), 'declarations': closure['declarations']}), flush=True)
    except Exception:
        state['status'] = 'BLOCKED_OR_FAILED'
        state['failure'] = traceback.format_exc()
        save(out / 'receipt.json', state)
        (out / 'failure.txt').write_text(state['failure'])
        raise

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', required=True, type=Path)
    p.add_argument('--commit', required=True)
    p.add_argument('--work', required=True, type=Path)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--support-path', default='verification/s4-m48-generic/GenericSupportChecks.lean')
    p.add_argument('--fresh-kernel', action='store_true')
    p.add_argument('--lean', type=Path, default=Path(os.environ.get('S4_S34PLUS_LEAN', shutil.which('lean') or 'lean')),
                   help='Pinned Lean4.35.0 executable (compiler bytes are checked)')
    p.add_argument('--cache', required=True, type=Path,
                   help='Existing read-only package stage containing lake-manifest.json and .lake/packages')
    p.add_argument('--fixture', type=Path, default=HERE / 'expected/S4GenericExpected.lean',
                   help='Frozen literal fixture, default expected/S4GenericExpected.lean beside this runner')
    a = p.parse_args()
    qualify(a.repo.resolve(), a.commit, a.work.resolve(), a.out.resolve(), a.support_path, a.fresh_kernel,
            a.lean, a.cache, a.fixture.resolve())
