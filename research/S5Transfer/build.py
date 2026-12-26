#!/usr/bin/env python3
"""Offline S5 build. Use a preinstalled Lean distribution and Mathlib object tree."""
import argparse
import concurrent.futures as cf
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO))
from research.RHRC.tools.lean_imports import strip_lean_comments

ROOTS = {
    'moments': 'S5Transfer.CheckMoments',
    'tensor': 'S5Transfer.Tensor',
    'native': 'S5Transfer.OrderOne',
    'suppliers': 'S5Transfer.Closed',
    'full': 'S5Transfer.Check',
}
FINAL = ('tensor_rh', 'displacement_eq_zero', 'order_one_bound', 'absolute',
         'contraction', 'absolute_supplier', 'contraction_supplier',
         'final_moments_of_expansion')
MOMENTS = ('equation10_of_expansion', 'short_eq', 'averaged_bounds')
REPORTS = {
    'tensor': ('eventual_no_excess', 'tensor_critical_line', 'tensor_rh'),
    'native': ('long_upper_of_zero_displacement', 'eventual_bounds',
               'suppliers_of_zero_displacement'),
    'suppliers': FINAL[1:-1],
    'full': FINAL,
    'moments': MOMENTS,
}
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
LOCAL = {'Zeta23', 'S5Transfer', 'OAI'}
PROHIBITED = ('Zeta23.RHReference.', 'Zeta23Arithmetic.', 'Zeta23WindowArithmetic.',
              'OAI.NumberTheory.ExtendedRiemannHypothesis.Main',
              'OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine',
              'OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures')
IMPORT = re.compile(r'^[ \t]*(?:(?:private|public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?(\S+)[ \t]*$', re.M)
IMPORT_START = re.compile(r'^[ \t]*(?:(?:private|public|meta)[ \t]+)*import[ \t]+', re.M)
ESCAPE = re.compile(r'\b(?:sorry|admit|sorryAx|native_decide|run_elab|Lean\.ofReduceBool)\b|^\s*(?:private\s+|public\s+)?axiom\s', re.M)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def module_file(name, suffix='.lean'):
    check(re.fullmatch(r'[\w.]+', name) and '..' not in name, 'invalid module ' + name)
    return Path(*name.split('.')).with_suffix(suffix)


def source(name):
    rel = module_file(name)
    return (REPO if name.startswith('Zeta23.') else HERE) / rel


def apply_port(name, text, patches):
    # The historical sources include CRLF files. Patch contexts use LF.
    if name in patches:
        text = text.replace('\r\n', '\n')
    original = text
    for before, after in patches.get(name, []):
        check(text.count(before) == 1, 'port context changed for ' + name)
        text = text.replace(before, after)
    if name.startswith('OAI.') and name in patches:
        def body(data):
            return re.sub(r'^import Mathlib(?:\.[\w.]+)?\n', '', data, flags=re.M)
        check(body(original) == body(text), 'tensor changes must be Mathlib imports only ' + name)
    return text


def graph(roots, patches):
    graph, broad = {}, set()

    def visit(name):
        check(not name.startswith(PROHIBITED), 'unapproved import ' + name)
        if name in graph:
            return
        ns = name.split('.')[0]
        if ns in {'Batteries', 'Lean', 'Mathlib'}:
            return
        check(ns in LOCAL and name != ns, 'unrecognized import ' + name)
        p = source(name)
        check(p.is_file() and not p.is_symlink(), 'missing plain source ' + str(p))
        text = strip_lean_comments(apply_port(name, p.read_text(encoding='utf-8'), patches))
        imports = IMPORT.findall(text)
        check(len(imports) == len(IMPORT_START.findall(text)), 'check import syntax in ' + name)
        bad = ESCAPE.search(text)
        if bad:
            raise ValueError('review escape in ' + name + ' ' + bad.group(0))
        graph[name] = []
        if 'Mathlib' in imports:
            broad.add(name)
        for dep in imports:
            visit(dep)
            if dep in graph:
                graph[name].append(dep)
    for root in roots:
        visit(root)
    for name in graphlib.TopologicalSorter(graph).static_order():
        if any(d in broad for d in graph[name]):
            broad.add(name)
    return graph, broad


def validate_sources():
    raw = (HERE / 'sources.json').read_bytes()
    lock = json.loads(raw)
    lock['digest'] = hashlib.sha256(raw).hexdigest()
    patches = json.loads((HERE / 'port.json').read_text())
    for name, digest in lock['files'].items():
        p = REPO / name
        check(p.resolve().is_relative_to(REPO) and not p.is_symlink() and sha(p) == digest,
              'source mismatch ' + name)
    all_modules, broad = graph(ROOTS.values(), patches)
    expected = {str(source(m).relative_to(REPO)) for m in all_modules}
    actual = {name for name in lock['files'] if name.endswith('.lean')}
    check(actual == expected, 'Lean source lock and import graph differ')
    local = {str(p.relative_to(REPO)) for folder in ('OAI', 'S5Transfer')
             for p in (HERE / folder).rglob('*.lean')}
    check(local == {s for s in expected if s.startswith('research/S5Transfer/')},
          'extra or missing modules in transfer directory')
    check(set(patches) <= set(all_modules), 'orphan compatibility change')
    for ns in sorted(LOCAL):
        print(ns, sum(m.startswith(ns + '.') for m in all_modules), 'modules', flush=True)
    return lock, patches, all_modules, broad


def print_axioms(text, expected):
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    found.extend((n, '') for n in re.findall(r"'([^']+)' does not depend on any axioms", text))
    table = {}
    for n, a in found:
        check(n not in table, 'duplicate axiom report for ' + n)
        table[n] = sorted({x.strip() for x in a.split(',') if x.strip()})
    for name in expected:
        check(name in table, 'missing axiom report for ' + name)
        check(set(table[name]) <= AXIOMS, 'additional axioms for ' + name + ' ' + str(table[name]))
    return {k: table[k] for k in expected}


def runtime_paths(distribution, mathlib, lock):
    lean = distribution / 'bin/lean'
    check(lean.is_file() and not lean.is_symlink(), 'supply a local Linux Lean distribution, not an installer')
    ml = mathlib.resolve()
    check(sha(ml / 'lake-manifest.json') == lock['mathlib_manifest_sha256'], 'wrong Mathlib manifest')
    check((ml / 'lean-toolchain').read_text().strip() == (HERE / 'lean-toolchain').read_text().strip(),
          'wrong Mathlib Lean version')
    check(sha(ml / 'Mathlib.lean') == lock['mathlib_umbrella_sha256'], 'wrong Mathlib umbrella')
    # No git invocation. The cached toolchain and Mathlib are trusted runtime inputs.
    git = ml / '.git'
    if (git / 'HEAD').is_file():
        rev = (git / 'HEAD').read_text().strip()
        if rev.startswith('ref: '):
            ref = rev[5:]
            if (git / ref).is_file():
                rev = (git / ref).read_text().strip()
            else:
                rev = next((line.split()[0] for line in (git / 'packed-refs').read_text().splitlines()
                            if line.endswith(' ' + ref)), '')
        check(rev == lock['mathlib'], 'wrong Mathlib checkout')
    packages = json.loads((ml / 'lake-manifest.json').read_text())['packages']
    paths = [ml / '.lake/build/lib/lean']
    check((paths[0] / 'Mathlib.olean').is_file(), 'prebuilt Mathlib.olean required')
    deps = ml / '.lake/packages'
    if not deps.is_dir() and ml.parent.name == 'packages':
        deps = ml.parent
    paths.extend(deps / p['name'] / '.lake/build/lib/lean' for p in packages)
    paths = [p for p in paths if p.is_dir()]
    for path in paths + [distribution / 'lib/lean']:
        for ns in LOCAL:
            check(not (path / ns).exists() and not (path / (ns + '.olean')).exists(),
                  'unexpected shadow in ' + str(path))
    return lean, paths


def compile_all(args, lock, patches, modules, broad):
    out = args.out.resolve()
    check(not out.exists(), 'choose a fresh output directory')
    lean, paths = runtime_paths(args.lean_home.resolve(), args.mathlib, lock)
    src, dest, logs = (out / n for n in ('src', 'lib', 'logs'))
    for d in (src, dest, logs):
        d.mkdir(parents=True)
    env = {k: os.environ[k] for k in ('HOME', 'LANG', 'TMPDIR') if k in os.environ}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [dest, *paths])), LEAN_NUM_THREADS='1')
    version = subprocess.check_output([lean, '--version'], env=env, text=True).strip()
    check('version 4.34.1,' in version and lock['lean_commit'] in version, 'unexpected compiler ' + version)
    print(version, flush=True)
    selected = set()

    def include(m):
        if m not in selected:
            selected.add(m)
            for dep in modules[m]:
                include(dep)
    include(ROOTS[args.task])
    staged = {}
    for m in selected:
        p = src / module_file(m)
        p.parent.mkdir(parents=True, exist_ok=True)
        origin = source(m)
        data = origin.read_bytes()
        check(hashlib.sha256(data).hexdigest() == lock['files'][str(origin.relative_to(REPO))],
              'source changed before staging ' + m)
        data = apply_port(m, data.decode('utf-8'), patches).encode('utf-8')
        p.write_bytes(data)
        staged[m] = hashlib.sha256(data).hexdigest()

    def build(m):
        obj = dest / module_file(m, '.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        opts = (['-DautoImplicit=false'] if m.startswith('OAI.') else
                ['-DrelaxedAutoImplicit=false', '-DmaxHeartbeats=800000', '-Dpp.unicode.fun=true'])
        cmd = [str(lean), '-j1', '-s65536', *opts, '-o', str(obj), str(module_file(m))]
        log = logs / (m + '.log')
        start = time.monotonic()
        with log.open('wb') as stream:
            status = subprocess.run(cmd, env=env, cwd=src, stdout=stream, stderr=subprocess.STDOUT).returncode
        row = dict(module=m, exit=status, seconds=round(time.monotonic()-start, 3),
                   command=cmd, source_sha256=sha(src / module_file(m)), log_sha256=sha(log))
        check(row['source_sha256'] == staged[m], 'staged source changed ' + m)
        if status != 0 or not obj.is_file():
            raise RuntimeError(f'{m} failed with code {status}, see {log}')
        text = log.read_text(encoding='utf-8')
        check('sorryAx' not in text and 'declaration uses ' + chr(96) + 'sorry' not in text,
              'proof gap in ' + m)
        for task, root in ROOTS.items():
            if m == root:
                ns = ('Zeta23.Step4Compression.Native.S5.Moments.' if task == 'moments'
                      else 'Zeta23.S5Transfer.')
                row['axioms'] = print_axioms(text, [ns + k for k in REPORTS[task]])
        row['olean_sha256'] = sha(obj)
        return row

    plan = graphlib.TopologicalSorter({m: modules[m] for m in sorted(selected)})
    plan.prepare()
    ready, running = [], {}
    done = 0
    with (out / 'modules.jsonl').open('w', encoding='utf-8') as receipt, cf.ThreadPoolExecutor(args.jobs) as pool:
        while plan.is_active():
            ready.extend(plan.get_ready())
            ready.sort(key=lambda m: (m in broad, m), reverse=True)
            while ready and len(running) < args.jobs:
                m = ready.pop()
                running[pool.submit(build, m)] = m
            for job in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                m = running.pop(job)
                row = job.result()
                print(json.dumps(row, sort_keys=True), file=receipt, flush=True)
                done += 1
                print(f'{done}/{len(selected)} {m}', flush=True)
                plan.done(m)
    check(done == len(selected), 'incomplete build')
    check(sha(HERE / 'sources.json') == lock['digest'], 'source lock changed during build')
    result = dict(task=args.task, root=ROOTS[args.task], count=done, lean=version,
                  lock=lock['digest'], modules_sha256=sha(out / 'modules.jsonl'))
    (out / 'success.json').write_text(json.dumps(result, indent=2) + '\n')
    print('PASS', args.task, 'only')


def replay(lock, reconstruct=False):
    """Run isolated Python without site packages or user-provided import paths."""
    def run(folder, *opts):
        subprocess.run([sys.executable, '-I', '-B', '-O', '-S', folder / 'verify.py', *opts],
                       cwd=folder, check=True)

    if not reconstruct:
        run(HERE / 'replay')
        return
    rel = HERE.relative_to(REPO) / 'replay'
    evidence = rel / 'evidence'
    expected = {}
    with tempfile.TemporaryDirectory(prefix='s5-replay-') as tmp:
        base = Path(tmp)
        for name, digest in lock['files'].items():
            f = Path(name)
            if f.is_relative_to(evidence):
                expected[name] = digest
            elif f.is_relative_to(rel) or f.is_relative_to('research/RHRC'):
                data = (REPO / f).read_bytes()
                check(hashlib.sha256(data).hexdigest() == digest, 'input changed ' + name)
                (base / f).parent.mkdir(parents=True, exist_ok=True)
                (base / f).write_bytes(data)
        run(base / rel, '--construct')
        seen = {str(f.relative_to(base)): sha(f) for f in (base / evidence).rglob('*') if f.is_file()}
        check(seen == expected and seen, 'reconstructed evidence differs from source lock')
        print('PASS regenerated', len(seen), 'evidence files byte for byte')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('task', choices=['sources', 'replay', 'reconstruct', *ROOTS])
    parser.add_argument('--mathlib', type=Path)
    parser.add_argument('--lean-home', type=Path)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    state = validate_sources()
    if args.task == 'sources':
        print('PASS source inventory only')
    elif args.task in ('replay', 'reconstruct'):
        replay(state[0], args.task == 'reconstruct')
    else:
        if not (args.out and args.mathlib and args.lean_home and 1 <= args.jobs <= 32):
            parser.error('compilation needs --mathlib DIR --lean-home DIR --out NEW_DIR and 1..32 jobs')
        compile_all(args, *state)


if __name__ == '__main__':
    main()
