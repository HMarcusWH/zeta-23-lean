#!/usr/bin/env python3
"""Serialize the R3-03 follow-up proposal with the unchanged central comparator helpers.

This generates source only. It does not extend or weaken the frozen 61-root
R2 registry, call Lean, or grant qualification. Central must route the proposal.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    repo, out = args.repo.resolve(), args.out.resolve()
    if out.exists() or out == repo or repo in out.parents:
        raise ValueError('Output must be new and outside source')
    here = repo / 'verification/step4-pr333/r3-s34plus-followup-20261210'
    record = json.loads((here / 'PROPOSED_ROOTS.json').read_text())
    if record['root_count'] != 8 or record['proof_acceptance'] is not False:
        raise ValueError('Wrong proposal population or authority')
    for row in record['roots']:
        for kind in ('source', 'fixture', 'prebody_fixture'):
            data = (repo / row[kind]).read_bytes()
            if hashlib.sha256(data).hexdigest() != row[kind + '_sha256']:
                raise ValueError('Changed proposed input: ' + row[kind])
    central = repo / 'verification/step4-pr333/r2-integration-20261210/generate_probes.py'
    spec = importlib.util.spec_from_file_location('r3_retained_probe_serializer', central)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    helper = module.load_comparator(repo)
    out.mkdir(parents=True)
    source = out / 'source'
    seen = set()
    for row in record['roots']:
        if row['fixture'] not in seen:
            dest = source / (row['fixture_module'].replace('.', '/') + '.lean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo / row['fixture'], dest)
            seen.add(row['fixture'])
    for scope in sorted({r['scope'] for r in record['roots']}):
        rows = [r for r in record['roots'] if r['scope'] == scope]
        dest = source / ('R3FollowupProbe/Check' + module.module_stem(scope) + '.lean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(module.consumer(rows, helper))
    for suffix, (content, diagnostic) in module.control_sources(helper).items():
        (source / ('R3FollowupProbe/Control' + suffix + '.lean')).write_text(content)
    manifest = {
        'status': 'PROPOSED_COMPARISON_SOURCE_NOT_ELABORATED',
        'central_serializer_sha256': hashlib.sha256(central.read_bytes()).hexdigest(),
        'roots': record['roots'], 'proof_acceptance': False,
        'independent_supplier_admitted': False,
        'frozen_registry_modified': False, 'stock_checks': 0,
        'files': {str(p.relative_to(out)): {
            'sha256': hashlib.sha256(p.read_bytes()).hexdigest(),
            'size': p.stat().st_size} for p in source.rglob('*.lean')}}
    (out / 'proposal-source-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps({'roots': len(record['roots']), 'files': len(manifest['files']),
                      'status': manifest['status'], 'proof_acceptance': False}))


if __name__ == '__main__':
    main()
