#!/usr/bin/env python3
"""Authenticate all 87 compiled declaration origins after real direct4 gates.

This is metadata evidence. It does not qualify the two additional conditional
roots, discharge their premises, or replace any per-root dependency cut.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

TOOLING = 'verification/step4-pr333/r3-s3-followup-20261210/'
DIRECT_REVISIONS = {
    'be91813df24bc0fca4dd8c3bb78e1427d1ff0037f1ebc8c00a82627ceb90b499': 'e4b330cd680d56ee4f7e4e719eec96a18c70f956',
    '29325502eff40a9b2d5f9078a15ca17d3100de6ea2d7c26c22ba3be20e23ad60': '95ce9fd77b902fa0ad53393f87acb36ee4a7547c',
    '54dea61c405d88e2c24bed57d11c26acea2f96be1aa3d7812969524effea82e1': 'bc4ec62371deb217349ba5e956f78557e8cf88d7',
    'a4748c5358202eb27f3f086141b69ff75fba3305b9148d70b2ea8af0055aa57d': 'a10c4c7da56781dac570005c34cd68e4671dfaf9',
}
EXTRA = [
    'Zeta23Arithmetic.Research.Step4Compression.S3.ConditionalClosure',
    'Zeta23Arithmetic.Research.Step4Compression.S3.SpectralClosure',
]


def require(ok, message):
    if not ok:
        raise ValueError('S3_ORIGIN87: ' + message)


def load_tools(repo):
    relative = TOOLING + 'direct4_qualify.py'
    path = repo / relative
    require(path.is_file() and not path.is_symlink(), 'missing regular direct4 verifier')
    data = path.read_bytes()
    revision = DIRECT_REVISIONS.get(hashlib.sha256(data).hexdigest())
    require(revision is not None, 'unreviewed direct4 verifier bytes')
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location('r3_origin87_direct4', path)
    direct = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(direct)
    q, _, _ = direct.load_tools(repo)
    require(data == q.git(repo, '--no-replace-objects', 'show', 'HEAD:' + relative)
            == q.git(repo, '--no-replace-objects', 'show', revision + ':' + relative),
            'direct4 verifier differs from exact committed source')
    require(q.git(repo, '--no-replace-objects', 'merge-base', revision, 'HEAD').decode().strip() == revision,
            'direct4 verifier revision is not an ancestor')
    return q, direct


def context(repo, head, stage, direct_out):
    q, direct = load_tools(repo)
    direct.verify_closure(repo, head, stage, direct_out)
    donor = direct.narrow.read_json(direct_out / 'context.json')
    policy = direct.narrow.read_policy()
    auth = direct.narrow.authenticate_policy_sources(repo, head, policy,
                                                     repo / (TOOLING + 'SOURCE_REVISIONS.json'))
    modules = sorted({b['module'] for b in policy['origin_bindings'].values()})
    order = q.project_order(stage, modules)
    additional = [m for m in order if m not in set(donor['plan']['project_modules'])]
    require(additional == EXTRA, 'unexpected extra origin-census dependency cone')
    paths = {m: q.module_path(m) for m in EXTRA}
    extra_source = {}
    for module, relative in paths.items():
        data = q.git(repo, 'show', head + ':' + relative.as_posix())
        require(data == (repo / relative).read_bytes() == (stage / relative).read_bytes(),
                'additional source differs from exact head: ' + module)
        extra_source[module] = direct.narrow.sha_bytes(data)
    this = Path(__file__).resolve()
    relative = this.relative_to(repo.resolve()).as_posix()
    require(relative == TOOLING + 'origin87_qualify.py' and this.read_bytes() ==
            q.git(repo, 'show', head + ':' + relative), 'origin driver is not the committed same-head source')
    bindings = [{'name': name, 'module': binding['module']}
                for name, binding in sorted(policy['origin_bindings'].items())]
    require(len(bindings) == 87 and len(modules) == 45, 'wrong exact origin population')
    result = {'head': head, 'tree': donor['tree'], 'bindings': bindings, 'modules': modules,
              'additional_modules': additional, 'additional_source_sha256': extra_source,
              'source_authentication': auth, 'driver_sha256': direct.narrow.sha(this),
              'direct_out': str(direct_out), 'direct_driver_sha256': direct.narrow.sha(Path(direct.__file__)),
              'direct_stock_sha256': direct.narrow.sha(direct_out / 'direct4-stock.json'),
              'direct_closure_sha256': direct.narrow.sha(direct_out / 'direct4-closure.json'),
              'direct_context_sha256': direct.narrow.sha(direct_out / 'context.json')}
    return q, direct, result


def probe_source(bindings, destination):
    imports = 'import Lean\n' + ''.join('import ' + m + '\n' for m in sorted({b['module'] for b in bindings}))
    entries = ',\n'.join('    (`' + b['name'] + ', `' + b['module'] + ')' for b in bindings)
    return imports + '''
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let expected : Array (Name × Name) := #[
''' + entries + '''
  ]
  let mut rows : Array Json := #[]
  for (name, origin) in expected do
    unless env.contains name do throwError "missing bound declaration {name}"
    let some idx := env.getModuleIdxFor? name | throwError "missing bound origin {name}"
    let some actual := env.header.moduleNames[idx.toNat]? | throwError "invalid origin index {name}"
    unless actual == origin do throwError "wrong bound origin {name}: {actual}, expected {origin}"
    rows := rows.push (Json.mkObj [("name", .str name.toString), ("module", .str actual.toString)])
  let result := Json.mkObj [("schema", .str "S3_COMPILED_ORIGIN_CENSUS_V1"),
    ("count", toJson rows.size), ("bindings", .arr rows)]
  liftIO <| IO.FS.writeFile ⟨''' + json.dumps(str(destination)) + '''⟩ result.compress
'''


def check_census(record, expected):
    require(record == {'schema': 'S3_COMPILED_ORIGIN_CENSUS_V1', 'count': 87, 'bindings': expected},
            'compiled origin census is missing, changed, duplicated, reordered or misbound')


def command_plan(q, stage, out):
    profile = q.direct_elaboration_profile('compact', (stage / 'lakefile.toml').read_bytes())
    commands = []
    for module in EXTRA:
        relative = q.module_path(module)
        obj = stage / '.lake/build/lib/lean' / relative.with_suffix('.olean')
        argv = ['lake', 'env', 'lean', *q.direct_elaboration_args(relative.as_posix(), profile), '-o', obj, relative]
        commands.append(('origin-build-' + module, argv))
    commands.append(('origin87-compiled-census', q.lean(out / 'objects', '--tstack=400000', out / 'Origin87.lean')))
    return commands


def run(args):
    q, direct, ctx = context(args.repo, args.head, args.stage, args.direct_out)
    require(not args.out.exists() and args.out != args.stage and args.stage not in args.out.parents
            and args.repo not in args.out.parents and args.out != args.direct_out,
            'fresh external evidence directory required')
    for module in EXTRA:
        stem = args.stage / '.lake/build/lib/lean' / q.module_path(module).with_suffix('')
        require(not any(stem.parent.glob(stem.name + '.*')), 'inherited additional object: ' + module)
    args.out.mkdir(parents=True)
    (args.out / 'objects').mkdir()
    direct.narrow.save_new(args.out / 'context.json', ctx)
    probe = args.out / 'Origin87.lean'
    probe.write_text(probe_source(ctx['bindings'], args.out / 'origins.json'))
    commands = q.Commands(args.stage, args.out)
    try:
        plan = command_plan(q, args.stage, args.out)
        for tag, argv in plan:
            commands.run(tag, argv)
        check_census(direct.narrow.read_json(args.out / 'origins.json'), ctx['bindings'])
        _, _, after = context(args.repo, args.head, args.stage, args.direct_out)
        require(after == ctx, 'source or direct prerequisite changed during census')
        retained = {}
        for module in EXTRA:
            q.retain_objects(args.stage / '.lake/build/lib/lean', args.out / 'additional-objects', module, retained)
        record = {'schema': 'S3_ORIGIN87_RECEIPT_V1', 'status': 'PASS_ALL_87_COMPILED_DECLARATION_ORIGINS',
                  'head': args.head, 'tree': ctx['tree'], 'binding_count': 87, 'module_count': 45,
                  'context_sha256': direct.narrow.sha(args.out / 'context.json'),
                  'probe_sha256': direct.narrow.sha(probe), 'census_sha256': direct.narrow.sha(args.out / 'origins.json'),
                  'additional_objects': direct.project_object_inventory(q, args.stage, EXTRA),
                  'retained_objects': {str(Path(p).relative_to(args.out)): digest for p, digest in retained.items()},
                  'commands': {tag: direct.narrow.sha(args.out / (tag + '.command.json')) for tag, _ in plan},
                  'proof_acceptance': False, 'full_qualification': False, 'original_unit_discharge': [],
                  'scope': 'Compiled declaration-origin metadata only; per-root dependency restrictions remain separate.'}
        direct.narrow.save_new(args.out / 'origin87.json', record)
        verify(args)
    except Exception as error:
        direct.narrow.save_new(args.out / 'origin87-failure.json',
                              {'head': args.head, 'error': str(error), 'proof_acceptance': False})
        raise


def verify(args):
    q, direct, ctx = context(args.repo, args.head, args.stage, args.direct_out)
    record = direct.narrow.read_json(args.out / 'origin87.json')
    require(record['schema'] == 'S3_ORIGIN87_RECEIPT_V1' and record['status'] == 'PASS_ALL_87_COMPILED_DECLARATION_ORIGINS'
            and record['head'] == args.head and record['tree'] == ctx['tree']
            and record['binding_count'] == 87 and record['module_count'] == 45
            and record['proof_acceptance'] is False and record['full_qualification'] is False
            and record['original_unit_discharge'] == [], 'wrong source, population or disposition')
    require(direct.narrow.read_json(args.out / 'context.json') == ctx
            and direct.narrow.sha(args.out / 'context.json') == record['context_sha256'], 'context changed')
    require((args.out / 'Origin87.lean').read_text() == probe_source(ctx['bindings'], args.out / 'origins.json')
            and direct.narrow.sha(args.out / 'Origin87.lean') == record['probe_sha256'], 'origin probe changed')
    check_census(direct.narrow.read_json(args.out / 'origins.json'), ctx['bindings'])
    require(direct.narrow.sha(args.out / 'origins.json') == record['census_sha256'], 'census bytes changed')
    require(direct.project_object_inventory(q, args.stage, EXTRA) == record['additional_objects'],
            'additional object bytes or population changed')
    expected_retained = {'additional-objects/' + p: digest for p, digest in record['additional_objects'].items()}
    require(record['retained_objects'] == expected_retained, 'retained additional object census differs')
    actual_retained = {p.relative_to(args.out).as_posix() for p in (args.out / 'additional-objects').rglob('*') if p.is_file()}
    require(actual_retained == set(expected_retained), 'retained additional objects missing or added')
    for relative, digest in expected_retained.items():
        require(direct.narrow.sha(args.out / relative) == digest, 'retained additional object changed: ' + relative)
    plan = command_plan(q, args.stage, args.out)
    require(set(record['commands']) == {tag for tag, _ in plan}, 'command population changed')
    for tag, argv in plan:
        command, _ = direct.verify_command(q, args.out, tag, record['commands'][tag], argv)
        require(command['cwd'] == str(args.stage), 'wrong execution stage')
    return record


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('phase', choices=['run', 'verify'])
    for name in ['repo', 'stage', 'direct-out', 'out']:
        p.add_argument('--' + name, required=True, type=Path)
    p.add_argument('--head', required=True)
    args = p.parse_args(argv)
    for name in ['repo', 'stage', 'direct_out', 'out']:
        setattr(args, name, getattr(args, name).resolve())
    (run if args.phase == 'run' else verify)(args)
    print('PASS_ALL_87_COMPILED_DECLARATION_ORIGINS')
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (ValueError, OSError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
