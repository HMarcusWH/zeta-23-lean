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
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PINS = {
    'Zeta23/OPICANativeTerminal/AuditCore.lean': 'db6ebe257f417aecf189c5e8831d19d5c2b3c390769e38601dfed46fddf2ee3b',
    'research/S5Transfer/build.py': '941382becf310815e0381a4fca2a73bc1371b807ad861122b0f22c6bc9a4b3d3',
    'research/RHRC/tools/lean_imports.py': '1a3e27a260a5f18fdba2de34c074f1126ab852da6b382d145bb76e44d15ac9da',
    'research/S5Transfer/sources.json': 'c38115fdc383afc8af2319b6d79e26235d93d5e260a1d3c03fb570d937cad44f',
    'research/S5Transfer/port.json': '837ed21d879bd11e9cfea660a30f7b8fac52608fe88ec3ba255340cf30023c5d',
}
REPORTS = {
    'NativeTensor.Witness': ['prepare'],
    'NativeTensor.Compare': ['incompatible'],
    'NativeTensor.S5': ['jointHorizon', 'orderOne', 'absolute', 'contraction'],
    'NativeTensor.C1': ['matchedEnergy', 'cofinalBoth', 'nativeC1'],
    'NativeTensor.Finish': ['throughGeneratedPair'],
}
STAGES = {'s5': 'S5', 'c1': 'C1', 'finish': 'Finish'}
REFERENCE = {'Zeta23.RHReference.' + m for m in
             ('CompactEnergyRate', 'Step123MomentHandoff', 'CompactEnergyClosure')}
DENY = re.compile(r'\b(?:tensor_rh|tensor_critical_line|primeTarget|eventual_no_excess|'
                  r'displacement_eq_zero|displacement_zero_iff_stock_rh|suppliers_of_zero_displacement|'
                  r'unsafe|run_cmd|elab|CriticalLine)\b')
BANNED = ('S5Transfer.', 'Zeta23Arithmetic.', 'Zeta23WindowArithmetic.',
          'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem',
          'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Target')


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


def check_source(old, m, clean):
    require(not old.ESCAPE.search(clean) and not DENY.search(clean), 'forbidden source ' + m)
    if m != 'NativeTensor.Finish':
        require(not re.search(r'\bRiemannHypothesis\b', clean), 'RH in supplier ' + m)
    imports = old.IMPORT.findall(clean)
    require(len(imports) == len(old.IMPORT_START.findall(clean)), 'unknown import syntax ' + m)
    if m == 'NativeTensor.Finish':
        require(imports == ['NativeTensor.C1'], 'endpoint must import C1 alone')
    require(not any(d.startswith(BANNED) for d in imports), 'forbidden import ' + m)
    return [d for d in imports if d.split('.')[0] not in {'Mathlib', 'Lean', 'Batteries'}]


def closure(graph, root):
    seen = set()
    todo = [root]
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(graph[m])
    return seen


def check_graph(graph, stage, extra):
    list(graphlib.TopologicalSorter(graph).static_order())
    s5 = closure(graph, 'NativeTensor.S5')
    require(not s5.intersection(extra), 'C1 inputs in S5')
    require({m for m in s5 if m.startswith('NativeTensor.')} ==
            {'NativeTensor.Witness', 'NativeTensor.Compare', 'NativeTensor.S5'}, 'wrong S5 receiver')
    if stage != 's5':
        c1 = closure(graph, 'NativeTensor.C1')
        require(c1 - s5 == set(extra) | {'NativeTensor.C1'}, 'incorrect C1 extension')
        require('NativeTensor.S5' not in c1, 'C1 must not depend on S5')
        require('NativeTensor.Compare' in c1, 'missing common arithmetic')
    return s5


def plan(old, stage):
    lock, patches, base, broad = old.validate_sources()
    graph, sources, stages = {}, {}, {}
    extra = json.loads((HERE / 'c1-sources.json').read_text())
    ports = json.loads((HERE / 'c1-port.json').read_text())
    require(len(extra) == 312 and not set(extra).intersection(base), 'C1 inventory')
    require(set(ports) <= set(extra), 'orphan C1 compatibility edit')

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
            require(m in REPORTS or m in extra, 'unknown module ' + m)
            if m.startswith('Zeta23.RHReference.'):
                require(m in REFERENCE, 'unapproved conditional source ' + m)
            f = (REPO if m in extra else HERE) / old.module_file(m)
            require(f.is_file() and not f.is_symlink(), 'invalid input ' + m)
            raw = f.read_bytes()
            if m in extra:
                require(digest(raw) == extra[m], 'modified C1 input ' + m)
                data = old.apply_port(m, raw.decode(), ports).encode()
                text = old.strip_lean_comments(data.decode())
                require(not old.ESCAPE.search(text), 'proof escape ' + m)
                imports = old.IMPORT.findall(text)
                require(len(imports) == len(old.IMPORT_START.findall(text)), 'check syntax ' + m)
                deps = [d for d in imports if not d.startswith('Mathlib.')]
            else:
                data = raw
                deps = check_source(old, m, old.strip_lean_comments(data.decode()))
        graph[m] = deps
        sources[m] = data
        for d in deps:
            visit(d)

    for name, suffix in STAGES.items():
        before = set(graph)
        visit('NativeTensor.' + suffix)
        check_graph(graph, name, extra)
        stages[name] = set(graph) - before
        print(name, 'additional modules', len(stages[name]), 'total', len(graph), flush=True)
        if name == stage:
            break
    for name, members in stages.items():
        expected = {'s5': 1391, 'c1': 313, 'finish': 1}[name]
        require(len(members) == expected, 'updated scope needs review ' + name)
    return lock, sources, graph, broad, stages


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


def audit(old, lean, out, env, graph, stage):
    """Compile the verification code separately. No proof imports the audit."""
    folder = out / 'audit'
    folder.mkdir(exist_ok=True)
    env = dict(env, NATIVE_AUDIT_DIR=str(folder),
               LEAN_PATH=str(folder) + os.pathsep + env['LEAN_PATH'])
    suffix = STAGES[stage]
    key = 'NativeTensor.' + suffix
    name = 'Zeta23.NativeTensor.' + {'s5': 'orderOne', 'c1': 'nativeC1',
                                      'finish': 'throughGeneratedPair'}[stage]
    commands = []
    for m in (['NativeAuditCore', 'Audit'] if stage == 's5' else []) + ['Check' + suffix]:
        rel = old.module_file(m)
        # Lean chooses a search root for a whole top-level namespace.
        # Keep the byte-identical verifier in a flat module to avoid shadowing Zeta23.
        src = (REPO / 'Zeta23/OPICANativeTerminal/AuditCore.lean' if m == 'NativeAuditCore'
               else HERE / 'audit' / rel)
        dst = folder / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())
        log = folder / (m + '.log')
        cmd = [str(lean), '-j1', '-s65536', '-o', str(rel.with_suffix('.olean')), str(rel)]
        with log.open('wb') as stream:
            rc = subprocess.run(cmd, env=env, cwd=folder, stdout=stream, stderr=subprocess.STDOUT).returncode
        print(log.read_text()[-4000:], flush=True)
        require(rc == 0 and dst.with_suffix('.olean').is_file(), 'audit failure ' + m)
        commands.append(dict(command=cmd, exit=rc, source=old.sha(dst), log=old.sha(log)))
    trace = folder / (name + '.jsonl')
    allowed = closure(graph, key)
    origins = set()
    count = 0
    with trace.open() as stream:
        for line in stream:
            origin, decl = json.loads(line)
            if origin.startswith(('NativeTensor.', 'Zeta23.', 'OAI.')):
                require(origin in allowed, 'off-route proof origin ' + origin)
            origins.add(origin)
            count += 1
    require(key in origins and f'AUDITED {name} {count}' in log.read_text(), 'incomplete closure')
    result = dict(root=name, count=count, declarations=old.sha(trace), commands=commands,
                  project_origins=sorted(origins.intersection(allowed)))
    (out / (stage + '-audit.json')).write_text(json.dumps(result, indent=2) + '\n')


def build(args, old, lock, sources, graph, broad, stages):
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
    completed = set()
    with receipt.open('w') as stream:
        for stage, members in stages.items():
            print('Starting', stage, flush=True)
            selected = {m: [d for d in graph[m] if d not in completed] for m in sorted(members)}
            schedule(selected, broad, args.jobs, one, stream)
            audit(old, lean, out, env, graph, stage)
            completed.update(members)
            result = dict(compiler=version, total=len(completed), stage=stage, modules=len(members),
                          source_lock=lock['digest'], records=old.sha(receipt), bytes=receipt.stat().st_size,
                          commit=os.getenv('GITHUB_SHA'), tree=os.getenv('SOURCE_TREE'),
                          cache_enabled=bool(cache), audit=old.sha(out / (stage + '-audit.json')),
                          scope='Lean compilation, transitive axiom and supplier route checks')
            (out / (stage + '-compiled.json')).write_text(json.dumps(result, indent=2) + '\n')
            print('PASS Lean', stage, flush=True)
    require(completed == graph.keys(), 'incomplete build')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['sources', *STAGES])
    parser.add_argument('--lean-home', type=Path)
    parser.add_argument('--mathlib', type=Path)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--cache', type=Path)
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    old = driver()
    data = plan(old, 'finish' if args.mode == 'sources' else args.mode)
    if args.mode == 'sources':
        print('Source inventory only')
        return
    require(args.out and args.lean_home and args.mathlib and 1 <= args.jobs <= 32, 'missing inputs')
    build(args, old, *data)


if __name__ == '__main__':
    main()
