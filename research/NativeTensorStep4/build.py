#!/usr/bin/env python3
"""Stage and compile the native tensor suppliers with the S5 toolchain."""
import argparse
import concurrent.futures as cf
import graphlib
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PINS = {
    'research/S5Transfer/build.py': '941382becf310815e0381a4fca2a73bc1371b807ad861122b0f22c6bc9a4b3d3',
    'research/RHRC/tools/lean_imports.py': '1a3e27a260a5f18fdba2de34c074f1126ab852da6b382d145bb76e44d15ac9da',
    'research/S5Transfer/sources.json': 'c38115fdc383afc8af2319b6d79e26235d93d5e260a1d3c03fb570d937cad44f',
    'research/S5Transfer/port.json': '837ed21d879bd11e9cfea660a30f7b8fac52608fe88ec3ba255340cf30023c5d',
}
REPORTS = {
    'NativeTensor.Witness': ['prepare'],
    'NativeTensor.Compare': ['incompatible'],
    'NativeTensor.S5': ['jointHorizon', 'orderOne', 'absolute', 'contraction'],
}
DENY = re.compile(r'\b(?:tensor_rh|tensor_critical_line|primeTarget|eventual_no_excess|'
                  r'displacement_eq_zero|displacement_zero_iff_stock_rh|suppliers_of_zero_displacement|'
                  r'RiemannHypothesis|CriticalLine)\b')
BANNED = ('S5Transfer.', 'Zeta23Arithmetic.', 'Zeta23WindowArithmetic.',
          'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem')


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def driver():
    for path, want in PINS.items():
        require(digest((REPO / path).read_bytes()) == want, 'pin changed ' + path)
    spec = importlib.util.spec_from_file_location('s5_driver', REPO / 'research/S5Transfer/build.py')
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    return old


def plan(old):
    lock, patches, base, broad = old.validate_sources()
    graph, sources = {}, {}

    def visit(m):
        if m in graph:
            return
        require(not m.startswith(BANNED), 'forbidden module ' + m)
        if m in base:
            f = old.source(m)
            raw = f.read_bytes()
            require(digest(raw) == lock['files'][str(f.relative_to(REPO))], 'modified base ' + m)
            data = old.apply_port(m, raw.decode(), patches).encode()
            deps = base[m]
        else:
            require(m in REPORTS, 'unknown module ' + m)
            f = HERE / old.module_file(m)
            require(f.is_file() and not f.is_symlink(), 'invalid input ' + m)
            data = f.read_bytes()
            clean = old.strip_lean_comments(data.decode())
            require(not old.ESCAPE.search(clean) and not DENY.search(clean), 'forbidden source ' + m)
            deps = old.IMPORT.findall(clean)
            require(len(deps) == len(old.IMPORT_START.findall(clean)), 'unknown import syntax ' + m)
        graph[m] = deps
        sources[m] = data
        for d in deps:
            visit(d)

    visit('NativeTensor.S5')
    list(graphlib.TopologicalSorter(graph).static_order())
    require(set(REPORTS) <= graph.keys(), 'incomplete project graph')
    print('S5 project modules', len(graph), flush=True)
    return lock, sources, graph, broad


def schedule(graph, broad, jobs, one, stream):
    state = graphlib.TopologicalSorter(graph)
    state.prepare()
    ready, running, failed, blocked = [], {}, set(), set()
    count = 0
    with cf.ThreadPoolExecutor(jobs) as pool:
        while state.is_active():
            ready.extend(state.get_ready())
            ready.sort(key=lambda m: (m in broad, m), reverse=True)
            while ready and len(running) < jobs:
                m = ready.pop()
                if any(d in failed or d in blocked for d in graph[m]):
                    blocked.add(m)
                    state.done(m)
                else:
                    running[pool.submit(one, m)] = m
            if not running:
                continue
            for job in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                m = running.pop(job)
                record = job.result()
                if record['exit'] != 0:
                    failed.add(m)
                print(json.dumps(record, sort_keys=True), file=stream, flush=True)
                count += 1
                print(f'{count}/{len(graph)} {m}', 'cached' if record.get('cached') else '', flush=True)
                state.done(m)
    require(not failed and count == len(graph), f'failed {sorted(failed)}, blocked {len(blocked)}')


def build(args, old, lock, sources, graph, broad):
    out = args.out.resolve()
    require(not out.exists() and not out.is_relative_to(REPO), 'choose a fresh external output')
    prefix = args.lean_home.resolve()
    lean, paths = old.runtime_paths(prefix, args.mathlib, lock)
    for path in [*paths, prefix / 'lib/lean']:
        require(not (path / 'NativeTensor').exists(), 'unexpected project shadow')
    src, dest, logs = (out / n for n in ('src', 'lib', 'logs'))
    for d in (src, dest, logs):
        d.mkdir(parents=True)
    env = {k: os.environ[k] for k in ('HOME', 'LANG', 'TMPDIR') if k in os.environ}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [dest, *paths])), LEAN_NUM_THREADS='1')
    version = subprocess.check_output([lean, '--version'], env=env, text=True).strip()
    require('version 4.34.1,' in version and lock['lean_commit'] in version, 'wrong compiler')
    print(version, flush=True)
    (out / 'imports.json').write_text(json.dumps(graph, sort_keys=True, indent=2))
    for m, data in sources.items():
        f = src / old.module_file(m)
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(data)
    # Optional incremental development cache. Only inherited modules qualify.
    # A changed transitive input invalidates the entire dependent subtree.
    cache = args.cache.resolve() if args.cache else None
    if cache:
        require(not cache.is_relative_to(REPO) and not out.is_relative_to(cache)
                and not cache.is_relative_to(out), 'choose a separate cache')
    keys = {}
    for m in graphlib.TopologicalSorter(graph).static_order():
        keys[m] = digest(json.dumps([m, version, lock['digest'], digest(sources[m]),
                                     [keys[d] for d in graph[m]]]).encode())

    def one(m):
        rel = old.module_file(m)
        obj = dest / old.module_file(m, '.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        opts = (['-DautoImplicit=false'] if m.startswith('OAI.') else
                ['-DrelaxedAutoImplicit=false', '-DmaxHeartbeats=800000', '-Dpp.unicode.fun=true'])
        cmd = [str(lean), '-j1', '-s65536', *opts, '-o', str(obj), str(rel)]
        log = logs / (m + '.log')
        start = time.monotonic()
        entry = cache / keys[m] if cache and m not in REPORTS else None
        meta = entry / 'record.json' if entry else None
        if meta and meta.is_file():
            row = json.loads(meta.read_text())
            require(row['exit'] == 0 and row['module'] == m and row['key'] == keys[m]
                    and row['source'] == digest(sources[m]), 'wrong cached input ' + m)
            for name, want in row['objects'].items():
                require(name == Path(name).name and name.startswith(obj.stem + '.'), 'bad object name')
                data = (entry / name).read_bytes()
                require(digest(data) == want, 'damaged cached object ' + m)
                (obj.parent / name).write_bytes(data)
            log.write_bytes((entry / 'compiler.log').read_bytes())
            require(old.sha(log) == row['log'] and obj.exists(), 'bad cached output ' + m)
            return dict(row, cached=True)
        with log.open('wb') as stream:
            status = subprocess.run(cmd, env=env, cwd=src, stdout=stream, stderr=subprocess.STDOUT).returncode
        row = dict(module=m, key=keys[m], exit=status, seconds=round(time.monotonic()-start, 3),
                   command=cmd, source=old.sha(src / rel), log=old.sha(log), cached=False,
                   commit=os.getenv('GITHUB_SHA'), run=os.getenv('GITHUB_RUN_ID'))
        require(row['source'] == digest(sources[m]), 'modified staged input ' + m)
        s = log.read_text(errors='replace')
        if status != 0 or not obj.is_file():
            print('FAILED', m, status, s[-14000:], flush=True)
            row['exit'] = status or 1
            return row
        require('sorryAx' not in s and 'declaration uses ' + chr(96) + 'sorry' not in s, 'gap ' + m)
        if m in REPORTS:
            row['axioms'] = old.print_axioms(s, ['Zeta23.NativeTensor.' + k for k in REPORTS[m]])
            print(s[-3000:], flush=True)
        objects = list(obj.parent.glob(obj.stem + '.*'))
        row['objects'] = {p.name: old.sha(p) for p in objects if p.is_file()}
        if entry:
            entry.mkdir(parents=True, exist_ok=True)
            for n in row['objects']:
                (entry / n).write_bytes((obj.parent / n).read_bytes())
            (entry / 'compiler.log').write_bytes(log.read_bytes())
            meta.write_text(json.dumps(row))
        return row

    receipt = out / 'modules.jsonl'
    with receipt.open('w') as stream:
        schedule(graph, broad, args.jobs, one, stream)
    (out / 'compiled.json').write_text(json.dumps(dict(
        compiler=version, modules=len(graph), source_lock=lock['digest'], records=old.sha(receipt),
        commit=os.getenv('GITHUB_SHA'), tree=os.getenv('SOURCE_TREE'), cache_enabled=bool(cache),
        scope='Lean compilation and axiom reports only'), indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['sources', 's5'])
    parser.add_argument('--lean-home', type=Path)
    parser.add_argument('--mathlib', type=Path)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--cache', type=Path)
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    old = driver()
    data = plan(old)
    if args.mode == 'sources':
        print('Source inventory only')
        return
    require(args.out and args.lean_home and args.mathlib and 1 <= args.jobs <= 32, 'missing inputs')
    build(args, old, *data)


if __name__ == '__main__':
    main()
