"""Compare the ordered supplier build with separately declared native targets.

Adapted from verification/rh-six/tensor/verify.py in d23da34a72bc. The
comparator's challenge stubs and intentionally invalid controls exist only
in fresh verification directories, never in the proof sources or solution.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

repo, out, src, judge, work = map(Path, sys.argv[1:6])
phase = sys.argv[6]
shared = repo / 'verification/direct-arithmetic-window'
s5 = repo / 'research/S5Transfer'
exporter = work / 'exporter/.lake/build/bin/lean4export'
kernels = ['Lean default', 'Lean paranoid', 'nanoda']
native = repo / 'research/NativeTensorStep4'
build_dir = work / 'build'
module = 'NativeTensorSolution'
ns = 'Zeta23.NativeTensor.'
expected = {
    'jointHorizon': ('(ε : ℝ) (hε : 0 < ε) (B : ℝ) : ∃ X : ℝ, B ≤ X ∧ admissibleX X ∧ '
                     'longStandard 1 X ≤ X ^ ε ∧ Real.log (1 + longStandard 1 X) / Real.log X ≤ ε'),
    'orderOne': ': S5Abs 1 ∧ S5Contract 1 0',
    'absolute': ': long_mobius_abs_supplier_independent_target',
    'contraction': ': long_mobius_contraction_supplier_independent_target',
    'cofinalBoth': ('(n : ℕ) (hn : 1 ≤ n) : ∃ L : ℝ, (n : ℝ) + 2 ≤ L ∧ '
                    'EvenMomentSliceLowerBound L (originalDetectorQuarticCutoff L) (1 / (n : ℝ)) ∧ '
                    'OddMomentSliceLowerBound L (originalDetectorQuarticCutoff L) (1 / (n : ℝ))'),
    'nativeC1': ': CofinalMomentSliceVanishingErrorBounds',
    'throughGeneratedPair': ': _root_.RiemannHypothesis',
}


def load(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


sys.path.insert(0, str(shared))
controls = load(shared / 'controls.py')
build = load(s5 / 'build.py')
check = build.check
sha = build.sha
settings = json.loads((shared / 'comparator/config.json').read_text())
check(set(settings['permitted_axioms']) == build.AXIOMS and
      settings['external_kernels']['nanoda'] == ['nanoda_bin'], 'unexpected kernel policy')
env = {k: os.environ[k] for k in ('HOME', 'LANG', 'TMPDIR', 'PATH') if k in os.environ}
env['PATH'] = str(src / 'bin') + os.pathsep + env['PATH']
judge_env = dict(env, PATH=str(judge / 'bin') + os.pathsep + env['PATH'])
judge_dir = work / 'judge'
judge_dir.mkdir(exist_ok=True)
exports = {}


def save(name, value):
    (out / name).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def command(args, folder, environment, logfile, success=True):
    print('+', *args, flush=True)
    with (out / logfile).open('wb') as stream:
        r = sp.run(args, cwd=folder, env=environment, stdout=stream, stderr=sp.STDOUT)
    text = (out / logfile).read_text(errors='replace')
    print(text[-4000:], flush=True)
    check((r.returncode == 0) == success, f'{logfile} returned {r.returncode}')
    return text, r.returncode


def fixture(label, name, source, paths=()):
    folder = work / label
    folder.mkdir()
    path = folder / (name + '.lean')
    path.write_text(source)
    (out / (label + '.lean')).write_text(source)
    e = dict(env, LEAN_PATH=os.pathsep.join(map(str, [folder, *paths])))
    command([src / 'bin/lean', '-j1', '-o', name + '.olean', path.name],
            folder, e, label + '-build.log')
    return folder


def export(label, name, folder, paths=()):
    path = work / (label + '.ndjson')
    e = dict(env, LEAN_PATH=os.pathsep.join(map(str, [folder, *paths])))
    # Same primitive and quotient closure as Lake 4.36. Explicit LEAN_PATH
    # replaces the first two arguments of this command ("lake env").
    args = controls.stage.comparator_export_command(src / 'bin/lake', exporter, name, settings)[2:]
    print('+', *args, flush=True)
    with path.open('xb') as stream, (out / (label + '-export.log')).open('wb') as errors:
        r = sp.run(args, cwd=folder, env=e, stdout=stream, stderr=errors)
    check(r.returncode == 0 and path.stat().st_size > 0, 'export failed for ' + label)
    exports[label] = dict(sha256=sha(path), size=path.stat().st_size, roots=args[3:])
    return path


def compare(label, challenge, solution, valid):
    cfg = out / (phase + '-config.json')
    save(cfg.name, settings)
    text, rc = command([judge / 'bin/lake', 'comparator', '--config', cfg,
                        '--challenge-from-export', challenge, '--solution-from-export', solution],
                       judge_dir, judge_env, label + '-comparator.log', success=valid)
    check(('Your solution is okay!' in text) == valid, 'incorrect verdict for ' + label)
    if valid:
        for kernel in kernels:
            check(kernel + ' kernel accepts the solution' in text, 'missing acceptance by ' + kernel)
    return text, rc


def git(path, ref):
    return sp.check_output(['git', '-C', path, 'rev-parse', ref], text=True).strip()


def tools():
    result = {}
    for key, prefix, commit, version, binaries in [
        ('source', src, '5045d0056413266e57c625dcd7c365b10e377c52', '4.34.1', ['lean', 'lake']),
        ('judge', judge, '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9', '4.36.0',
         ['lean', 'lake', 'leanchecker-paranoid', 'nanoda_bin'])]:
        text = sp.check_output([prefix / 'bin/lean', '--version'], text=True).strip()
        check(commit in text and 'version ' + version + ',' in text, key + ' toolchain mismatch')
        result[key] = dict(version=text, sha256={k: sha(prefix / 'bin' / k) for k in binaries})
    result['exporter'] = dict(commit=git(work / 'exporter', 'HEAD'), sha256=sha(exporter))
    check(result['exporter']['commit'] == '076e8e57707e813375e8f9da8bf989799ace9680', 'wrong exporter')
    return result


if phase == 'controls':
    binaries = tools()
    settings.update(challenge_module='ProbeChallenge', solution_module='ProbeSolution',
                    theorem_names=['native_tensor_probe'])
    folder = fixture('probe', 'ProbeChallenge', 'import Init\ntheorem native_tensor_probe : True := by sorry\n')
    challenge = export('probe', 'ProbeChallenge', folder)
    cases = {
        'clean': 'theorem native_tensor_probe : True := True.intro',
        'wrong-statement': 'theorem native_tensor_probe : True ∧ True := ⟨True.intro, True.intro⟩',
        'extra-axiom': 'axiom tensor_extra : True\ntheorem native_tensor_probe : True := tensor_extra',
    }
    for label, proof in cases.items():
        folder = fixture(label, 'ProbeSolution', 'import Init\n' + proof + '\n')
        solution = export(label, 'ProbeSolution', folder)
        text, rc = compare(label, challenge, solution, label == 'clean')
        if label == 'extra-axiom':
            check('axiom' in text.lower() and 'tensor_extra' in text, 'unexpected axiom diagnostic')
        if label == 'wrong-statement':
            check(re.search('type|statement|mismatch|match', text, re.I), 'unexpected statement diagnostic')
    bad = work / 'tampered.ndjson'
    controls.tamper_export(work / 'clean.ndjson', bad, 'native_tensor_probe')
    controls.validate_tampered_rejection(*compare('tampered', challenge, bad, False))
    save('controls.json', dict(accepted='clean', rejected=['wrong-statement', 'extra-axiom', 'tampered'],
                               tools=binaries, exports=exports, kernels=kernels))
elif phase == 'native':
    info = json.loads((out / 'controls.json').read_text())
    check(tools() == info['tools'], 'checker changed since controls')
    lock = json.loads((s5 / 'sources.json').read_text())
    ml = work / 'mathlib'
    _, paths = build.runtime_paths(src, ml, lock)
    lib = build_dir / 'lib'
    check(git(repo, 'HEAD') == os.environ['GITHUB_SHA'] and
          git(repo, 'HEAD^{tree}') == os.environ['SOURCE_TREE'], 'wrong checkout')
    records = (build_dir / 'modules.jsonl').read_bytes()
    graph = json.loads((build_dir / 'imports.json').read_text())
    rows = [json.loads(r) for r in records.splitlines()]
    check(len(rows) == len({r['module'] for r in rows}) == len(graph), 'incomplete build')
    check({r['module'] for r in rows} == set(graph), 'wrong modules')
    axioms = {}
    stages = {}
    for step in ('s5', 'c1', 'finish'):
        report = json.loads((build_dir / (step + '-compiled.json')).read_text())
        audit = build_dir / (step + '-audit.json')
        result = json.loads(audit.read_text())
        check(report['stage'] == step and report['commit'] == git(repo, 'HEAD') and
              report['tree'] == git(repo, 'HEAD^{tree}') and
              report['source_lock'] == sha(s5 / 'sources.json') and
              report['audit'] == sha(audit) and
              result['declarations'] == sha(build_dir / 'audit' / (result['root'] + '.jsonl')),
              'inconsistent source or route ' + step)
        prefix = records[:report['bytes']]
        check(len(prefix.splitlines()) == report['total'] and
              hashlib.sha256(prefix).hexdigest() == report['records'], 'wrong stage ' + step)
        stages[step] = report
    check(stages['s5']['total'] < stages['c1']['total'] < stages['finish']['total'] == len(rows)
          and stages['finish']['bytes'] == len(records), 'incorrect stage order')
    for row in rows:
        m = row['module']
        obj = lib / build.module_file(m, '.olean')
        check(row['exit'] == 0 and sha(obj) == row['objects'][obj.name]
              and row['source'] == sha(build_dir / 'src' / build.module_file(m))
              and row['log'] == sha(build_dir / 'logs' / (m + '.log')), 'invalid record ' + m)
        if m.startswith('NativeTensor.'):
            check(not row['cached'] and row['source'] == sha(native / build.module_file(m)),
                  'unexpected solution reuse ' + m)
            axioms.update(row['axioms'])
    roots = [ns + k for k in expected]
    check(all(set(axioms[n]) <= build.AXIOMS for n in roots), 'unexpected axiom')
    settings.update(challenge_module='NativeTensorChallenge', solution_module=module,
                    theorem_names=roots)
    # Only the original native definitions and stock statement are imported here.
    statements = ('import Zeta23.Step4Compression.Native.S5.Targets\n'
                  'import Zeta23.OPICARound4.ArithmeticFrontier.MomentSlices\n'
                  'import Mathlib.NumberTheory.LSeries.RiemannZeta\n'
                  'open Zeta23.CCM Zeta23.OPICARound4.ArithmeticFrontier\n'
                  'open Zeta23.Step4Compression.Native.S5\n' +
                  ''.join(f'theorem {ns}{k} {ty} := by sorry\n' for k, ty in expected.items()))
    challenge_dir = fixture('challenge', 'NativeTensorChallenge', statements, [lib, *paths])
    challenge = export('challenge', 'NativeTensorChallenge', challenge_dir, [lib, *paths])
    # The aggregator imports completed objects only. It never imports the challenge.
    solution_dir = fixture('solution', module,
                           'import NativeTensor.S5\nimport NativeTensor.Finish\n', [lib, *paths])
    solution = export('solution', module, solution_dir, [lib, *paths])
    save('exports.json', exports)
    compare('native', challenge, solution, True)
    receipt = dict(commit=git(repo, 'HEAD'), tree=git(repo, 'HEAD^{tree}'),
                   run_id=os.getenv('GITHUB_RUN_ID'), attempt=os.getenv('GITHUB_RUN_ATTEMPT'),
                   targets=roots, statements=expected, axioms=axioms,
                   mathlib=git(ml, 'HEAD'), stages=stages, reused=sum(r['cached'] for r in rows),
                   controls_sha256=sha(out / 'controls.json'), tools=info['tools'], exports=exports,
                   accepted_by=kernels, verdict='PASS', comparator_log_sha256=sha(out / 'native-comparator.log'))
    save('receipt.json', receipt)
    print(json.dumps(receipt, indent=2), flush=True)
else:
    raise SystemExit('expected controls or native')
