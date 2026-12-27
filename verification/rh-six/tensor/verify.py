"""Use the source compiler for both exports, then judge them in isolation."""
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
target = 'Zeta23.S5Transfer.tensor_rh'
module = 'S5Transfer.Tensor'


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
                    theorem_names=['tensor_probe'])
    folder = fixture('probe', 'ProbeChallenge', 'import Init\ntheorem tensor_probe : True := by sorry\n')
    challenge = export('probe', 'ProbeChallenge', folder)
    cases = {
        'clean': 'theorem tensor_probe : True := True.intro',
        'wrong-statement': 'theorem tensor_probe : True ∧ True := ⟨True.intro, True.intro⟩',
        'extra-axiom': 'axiom tensor_extra : True\ntheorem tensor_probe : True := tensor_extra',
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
    controls.tamper_export(work / 'clean.ndjson', bad, 'tensor_probe')
    controls.validate_tampered_rejection(*compare('tampered', challenge, bad, False))
    save('controls.json', dict(accepted='clean', rejected=['wrong-statement', 'extra-axiom', 'tampered'],
                               tools=binaries, exports=exports, kernels=kernels))
elif phase == 'tensor':
    info = json.loads((out / 'controls.json').read_text())
    check(tools() == info['tools'], 'checker changed since controls')
    lock = json.loads((s5 / 'sources.json').read_text())
    ml = work / 'mathlib'
    _, paths = build.runtime_paths(src, ml, lock)
    lib = work / 'build/lib'
    success = json.loads((work / 'build/success.json').read_text())
    modules = work / 'build/modules.jsonl'
    check(success['task'] == 'tensor' and success['root'] == module and
          success['count'] == 1016 and success['modules_sha256'] == sha(modules)
          and success['lock'] == sha(s5 / 'sources.json'), 'unexpected source build')
    rows = [json.loads(row) for row in modules.read_text().splitlines()]
    check(len(rows) == len({row['module'] for row in rows}) == 1016 and
          all(row['exit'] == 0 for row in rows), 'incomplete module set')
    root, = [row for row in rows if row['module'] == module]
    check(root['axioms'][target] == sorted(build.AXIOMS) and
          sha(lib / 'S5Transfer/Tensor.olean') == root['olean_sha256'], 'unexpected root or axioms')
    settings.update(challenge_module='TensorChallenge', solution_module=module, theorem_names=[target])
    statement = ('import Mathlib.NumberTheory.LSeries.RiemannZeta\n'
                 f'theorem {target} : _root_.RiemannHypothesis := by sorry\n')
    folder = fixture('challenge', 'TensorChallenge', statement, paths)
    challenge = export('challenge', 'TensorChallenge', folder, paths)
    solution = export('solution', module, lib, paths)
    save('exports.json', exports)
    compare('tensor', challenge, solution, True)
    receipt = dict(commit=git(repo, 'HEAD'), tree=git(repo, 'HEAD^{tree}'),
                   run_id=os.getenv('GITHUB_RUN_ID'), attempt=os.getenv('GITHUB_RUN_ATTEMPT'),
                   harness_sha=os.getenv('GITHUB_SHA'), theorem=target, statement='_root_.RiemannHypothesis',
                   module=module, mathlib=git(ml, 'HEAD'), build=success, root=root,
                   controls_sha256=sha(out / 'controls.json'), tools=info['tools'], exports=exports,
                   accepted_by=kernels, verdict='PASS', comparator_log_sha256=sha(out / 'tensor-comparator.log'))
    save('receipt.json', receipt)
    print(json.dumps(receipt, indent=2), flush=True)
else:
    raise SystemExit('expected controls or tensor')
