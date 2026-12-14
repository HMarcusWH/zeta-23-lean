#!/usr/bin/env python3
"""Generic support only: exact source, stock Lean, axiom report, fresh kernel."""
import hashlib, json, os, pathlib, re, subprocess, sys

P = pathlib.Path
MODE, stage_arg, out_arg = sys.argv[1:]
STAGE, OUT = P(stage_arg).resolve(), P(out_arg).resolve()
REPO = P(subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], text=True).strip())
OUT.mkdir(parents=True, exist_ok=True)
HEAD = subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD'], text=True).strip()
BASE = '35de178dbbca5700ec884f368ec7849075a296fe'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
TOOLCHAIN = 'leanprover/lean4:v4.35.0'
HERE = 'verification/s4-m48-generic/'
PREFIX = 'Zeta23/Step4Compression/Common/'
NAMES = ['ValuationPivotMatrix', 'ValuationQuotientPivots', 'PivotDeterminantPrice']
SOURCES = [PREFIX + x + '.lean' for x in NAMES]
MODULES = [p[:-5].replace('/', '.') for p in SOURCES]
FIXTURES = [HERE + 'GenericSupportChecks.lean', HERE + 'controls.mjs',
            HERE + 'qualify.py', '.github/workflows/s4-m48-generic-support.yml']
MANIFEST = 'verification/opica-native-terminal/MATHLIB_MANIFEST.json'
ROOTS = ['exists_independent_integral_span', 'integral_span_clearing_matrix',
         'exists_nonintegral_pivot_matrix', 'exists_irredundant_integral_span_mod',
         'exists_quotient_pivot_matrix', 'integral_span_recombination_matrix',
         'exists_quotient_pivot_recombination_matrix', 'norm_map_pow_eq_exp_price',
         'integral_span_clearing_matrix_price', 'integral_span_clearing_matrix_pow_price',
         'exists_quotient_pivot_matrix_pow_price', 'integral_span_recombination_matrix_price']
ROOTS = ['Zeta23.Step4Compression.Common.' + n for n in ROOTS]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
RECEIPT = OUT / 'generic-support-receipt.json'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def git(*args, cwd=REPO):
    return subprocess.check_output(['git', '-C', str(cwd), *args])


def source_inventory():
    rows = []
    for path in SOURCES + FIXTURES + [MANIFEST]:
        data = git('show', HEAD + ':' + path)
        local = REPO / path
        require(not local.is_symlink() and local.read_bytes() == data, 'checkout drift: ' + path)
        rows.append({'path': path, 'git_blob': blob(data), 'sha256': sha(data)})
    require(rows[0]['git_blob'] == 'cf50a47dd638f4146b615f6a584368fd552fedc3',
            'unchanged ValuationPivotMatrix drift')
    require(rows[-1]['git_blob'] == '4fb97032cff9044f1ad40f17668f4fcb8ec6d2c7',
            'pinned dependency manifest drift')
    return rows


def snapshot():
    rows = []
    for root, dirs, files in os.walk(STAGE):
        dirs[:] = sorted(d for d in dirs if d != '.lake')
        for d in dirs:
            require(not (P(root) / d).is_symlink(), 'stage directory symlink')
        for f in files:
            p = P(root) / f
            require(not p.is_symlink(), 'stage file symlink')
            rows.append({'path': p.relative_to(STAGE).as_posix(), 'sha256': sha(p.read_bytes())})
    return sorted(rows, key=lambda x: x['path'])


def write_receipt(r):
    RECEIPT.write_text(json.dumps(r, indent=2, sort_keys=True) + '\n')


require(os.environ.get('GITHUB_SHA', HEAD) == HEAD, 'requested source commit differs from checkout')
if MODE == 'prepare':
    inputs = source_inventory()
    require(not STAGE.exists(), 'stage must be newly created')
    STAGE.mkdir(parents=True)
    for path in SOURCES:
        target = STAGE / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(git('show', HEAD + ':' + path))
    (STAGE / 'GenericSupportChecks.lean').write_bytes(git('show', HEAD + ':' + FIXTURES[0]))
    cache_roots = set()
    for path in SOURCES + ['GenericSupportChecks.lean']:
        for line in (STAGE / path).read_text().splitlines():
            if re.match(r'^\s*(?:public\s+)?import\s+', line):
                match = re.fullmatch(r'\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)\s*(?:--.*)?', line)
                require(match is not None, 'unsupported import syntax: ' + path)
                name = match.group(1)
                require(name in MODULES or name.startswith('Mathlib.'), 'non-generic import: ' + name)
                if name.startswith('Mathlib.'):
                    cache_roots.add(name)
    require(bool(cache_roots), 'empty Mathlib cache root list')
    config = ('name = "S4M48Generic"\nversion = "0.1.0"\n'
              'defaultTargets = ["GenericSupportChecks"]\nmoreLeanArgs = ["--tstack=400000"]\n'
              '[leanOptions]\nrelaxedAutoImplicit = false\nmaxHeartbeats = 800000\npp.unicode.fun = true\n'
              '[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4"\n'
              'rev = "' + MATHLIB + '"\n[[lean_lib]]\nname = "Zeta23"\n'
              'roots = ' + json.dumps(MODULES) + '\nglobs = ' + json.dumps(MODULES) + '\n'
              '[[lean_lib]]\nname = "GenericSupportChecks"\n')
    (STAGE / 'lakefile.toml').write_text(config)
    (STAGE / 'lean-toolchain').write_text(TOOLCHAIN + '\n')
    manifest = json.loads(git('show', HEAD + ':' + MANIFEST))
    manifest['name'] = 'S4M48Generic'
    require(next(p for p in manifest['packages'] if p['name'] == 'mathlib')['rev'] == MATHLIB,
            'Mathlib revision drift')
    (STAGE / 'lake-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    (STAGE / 'Axioms.lean').write_text('import GenericSupportChecks\nset_option pp.universes false\n' +
                                     ''.join('#print axioms ' + n + '\n' for n in ROOTS))
    write_receipt({'schema': 'S4_M48_GENERIC_SUPPORT_V1', 'status': 'PREPARED',
                   'scope': 'three generic Common modules and literal generic consumers only',
                   'arithmetic_qualified': False, 'baseline': BASE, 'head': HEAD,
                   'tree': git('rev-parse', 'HEAD^{tree}').decode().strip(),
                   'run_id': os.environ.get('GITHUB_RUN_ID'),
                   'run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
                   'toolchain': TOOLCHAIN, 'mathlib': MATHLIB, 'inputs': inputs,
                   'stage_files': snapshot(), 'cache_roots': sorted(cache_roots),
                   'modules': MODULES, 'axiom_roots': ROOTS, 'commands': []})
    print('GENERIC_SUPPORT_STAGE_PREPARED', HEAD)
    sys.exit(0)

require(MODE == 'check', 'expected prepare or check')
r = json.loads(RECEIPT.read_text())
r['status'] = 'RUNNING'


def run(label, args):
    print(label + ': ' + ' '.join(args), flush=True)
    log = OUT / (label + '.log')
    with log.open('w') as stream:
        result = subprocess.run(args, cwd=STAGE, stdout=stream, stderr=subprocess.STDOUT)
    data = log.read_bytes()
    r['commands'].append({'label': label, 'argv': args, 'exit_code': result.returncode,
                          'log': log.name, 'log_sha256': sha(data)})
    write_receipt(r)
    if result.returncode:
        print('\n'.join(data.decode(errors='replace').splitlines()[-60:]), flush=True)
    require(result.returncode == 0, label + ' failed')
    return data.decode()


def verify_pins():
    manifest = json.loads((STAGE / 'lake-manifest.json').read_text())
    expected = json.loads(git('show', HEAD + ':' + MANIFEST))
    expected['name'] = 'S4M48Generic'
    require(manifest == expected, 'manifest changed')
    rows = manifest['packages']
    require(len({x['name'] for x in rows}) == len(rows), 'duplicate dependency')
    for p in rows:
        dep = STAGE / '.lake/packages' / p['name']
        require(p['type'] == 'git' and git('rev-parse', 'HEAD', cwd=dep).decode().strip() == p['rev'],
                'dependency revision drift: ' + p['name'])
        require(not git('status', '--porcelain', '--untracked-files=no', cwd=dep).strip(),
                'tracked dependency drift: ' + p['name'])
    return {p['name']: p['rev'] for p in rows}


def axiom_report(name, text):
    prefix = "'" + name + "'"
    starts = list(re.finditer(r'(?m)^' + re.escape(prefix) +
                             r' (?:depends on axioms:|does not depend on any axioms)', text))
    require(len(starts) == 1, 'missing or repeated axiom report: ' + name)
    tail = text[starts[0].start():]
    if re.match(re.escape(prefix) + r' does not depend on any axioms[ \t]*(?:\r?\n|$)', tail):
        return []
    match = re.match(re.escape(prefix) + r' depends on axioms:\s*\[([^\]]*)\][ \t]*(?:\r?\n|$)', tail)
    require(match is not None, 'malformed axiom report: ' + name)
    names = []
    for token in match.group(1).split(','):
        token = token.strip()
        if token not in ALLOWED:
            decorated = re.fullmatch(r"(Classical\.choice|Quot\.sound)\.\{[A-Za-z_][A-Za-z_0-9']*\}", token)
            require(decorated is not None, 'unapproved axiom: ' + token)
            token = decorated.group(1)
        names.append(token)
    require(len(names) == len(set(names)), 'duplicate axiom token')
    return sorted(names)


try:
    require(r['head'] == HEAD and source_inventory() == r['inputs'], 'source/fixture drift')
    require(snapshot() == r['stage_files'], 'prepared generic stage changed')
    require(not list((STAGE / '.lake/build/lib/lean').rglob('*.olean')), 'inherited project olean')
    controls = json.loads(run('finite-controls', ['node', str(REPO / FIXTURES[1])]))
    require(controls.get('status') == 'PASS' and controls.get('fixtures') == 28 and
            controls.get('checks') == 152, 'finite control summary mismatch')
    r['finite_controls'] = controls
    r['lean_version'] = run('lean-version', ['lean', '--version']).strip()
    require('version 4.35.0' in r['lean_version'] and 'eb6caf' in r['lean_version'],
            'unexpected Lean release or commit')
    prefix = P(run('lean-prefix', ['lean', '--print-prefix']).strip())
    r['compiler_binaries'] = {}
    for tool in ['lean', 'lake', 'leanchecker']:
        binary = prefix / 'bin' / tool
        require(os.access(binary, os.X_OK), 'missing executable: ' + str(binary))
        r['compiler_binaries'][tool] = sha(binary.read_bytes())
    run('mathlib-cache', ['lake', 'exe', 'cache', 'get', *r['cache_roots']])
    r['dependency_pins'] = verify_pins()
    require(not list((STAGE / '.lake/build/lib/lean').rglob('*.olean')), 'cache supplied project olean')
    run('stock-build', ['lake', 'build', *MODULES, 'GenericSupportChecks'])
    report = run('axioms', ['lake', 'env', 'lean', 'Axioms.lean'])
    r['axioms'] = {name: axiom_report(name, report) for name in ROOTS}
    run('fresh-kernel', ['lake', 'env', str(prefix / 'bin/leanchecker'),
                         '--fresh', '--verbose', 'GenericSupportChecks'])
    require(source_inventory() == r['inputs'] and snapshot() == r['stage_files'], 'final source drift')
    require(verify_pins() == r['dependency_pins'], 'final dependency drift')
    objects = STAGE / '.lake/build/lib/lean'
    expected = {p[:-5] + '.olean' for p in SOURCES} | {'GenericSupportChecks.olean'}
    actual = {p.relative_to(objects).as_posix() for p in objects.rglob('*.olean')}
    require(actual == expected, 'unexpected project olean scope: ' + str(actual))
    r['objects'] = {p: sha((objects / p).read_bytes()) for p in sorted(expected)}
    r['status'] = 'PASS_GENERIC_SUPPORT_ONLY'
    print('GENERIC_SUPPORT_ONLY_PASS', HEAD, flush=True)
except BaseException as error:
    r['status'] = 'FAILED'
    r['error'] = type(error).__name__ + ': ' + str(error)
    raise
finally:
    write_receipt(r)
