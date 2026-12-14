#!/usr/bin/env python3
"""Materialize an isolated official-cache view; never invoke Lean or edit sources."""
from __future__ import annotations

import argparse
import asyncio
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

WORK = Path('/workspace/scratch/a579a155ea87')
OLD = WORK / 'followup-evidence'
CHECKPOINT = Path('/workspace/library-files/r3-s3-followup-work-a579a155ea87')
EVIDENCE = CHECKPOINT / 'official-package-evidence'
CACHE = CHECKPOINT / 'official-additional-cache'
OBJECTS = CHECKPOINT / 'official-additional-package-objects'
VIEW = CHECKPOINT / 'official-package-view'
LEANTAR = Path('/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux/bin/leantar')
ENDPOINT = 'https://lakecache.blob.core.windows.net/mathlib4-master/f/'
MATHLIB_PIN = '56a005855ea17e0b0958f73ec801ae140b0a1679'
PACKAGES = {'Mathlib': 'mathlib', 'Batteries': 'batteries', 'Aesop': 'aesop',
            'Qq': 'Qq', 'ProofWidgets': 'proofwidgets', 'Plausible': 'plausible',
            'ImportGraph': 'importGraph', 'LeanSearchClient': 'LeanSearchClient'}
LEAN_SUFFIXES = ('ir.hash', 'olean.hash', 'olean.private', 'ir.sig.hash', 'ir.sig',
                 'ir', 'olean.server.hash', 'olean.private.hash', 'olean',
                 'olean.server', 'trace')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def lines(path):
    with Path(path).open() as stream:
        return [json.loads(line) for line in stream if line.strip()]


def write(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def write_lines(path, rows):
    with Path(path).open('w') as stream:
        for row in rows:
            stream.write(json.dumps(row, sort_keys=True, separators=(',', ':')) + '\n')


def identity(path):
    p = Path(path)
    return {'path': str(p), 'resolved_path': str(p.resolve()),
            'bytes': p.stat().st_size, 'sha256': sha(p)}


def by_module(rows):
    result = {row['module']: row for row in rows}
    require(len(result) == len(rows), 'duplicate module')
    return result


def relative_files(module):
    package = PACKAGES[module.split('.')[0]]
    prefix = Path('.lake') if package == 'mathlib' else Path('.lake/packages') / package / '.lake'
    stem = Path(*module.split('.'))
    lean = prefix / 'build/lib/lean' / stem
    ir = prefix / 'build/ir' / stem
    retained = [str(lean) + '.' + suffix for suffix in LEAN_SUFFIXES] + [str(ir) + '.c.hash']
    removed = [str(ir) + '.c', str(lean) + '.ilean', str(lean) + '.ilean.hash']
    return retained, removed


def prepare():
    cone = by_module(lines(OLD / 'full-package-cone.jsonl'))
    initial_receipt = read(OLD / 'missing-cache-acquisition.json')
    initial = by_module(initial_receipt['files'])
    full = by_module(lines(OLD / 'full-cache-acquisition.jsonl'))
    existing = by_module(read(OLD / 'full-package-existing.json'))
    require(len(cone) == 9031 and len(initial) == 143 and len(full) == 4885,
            'original module counts changed')
    require(not (initial.keys() & full.keys()), 'official archive partitions overlap')
    additional = set(cone) - set(initial) - set(full)
    require(len(additional) == 4003, 'additional module count mismatch')
    require(set(existing) == additional | set(initial), 'old existing partition mismatch')
    require(initial_receipt['mathlib_pin'] == MATHLIB_PIN, 'initial cache pin mismatch')
    require(len({x['archive'] for x in cone.values()}) == len(cone), 'duplicate archive key')
    for row in cone.values():
        require(re.fullmatch(r'[0-9a-f]{16}\.ltar', row['archive']) is not None, 'invalid archive key')
        require(row['module'].split('.')[0] in PACKAGES, 'unexpected package namespace')
    reused = []
    for provenance, source in [('initial-143', initial), ('full-4885', full)]:
        for module, row in source.items():
            require(module in cone, 'official module outside frozen census')
            archive = cone[module]['archive']
            require(row['url'] == ENDPOINT + archive, 'official archive URL/key mismatch')
            if provenance == 'initial-143':
                path = Path(row['path'])
                require(path.name == archive, 'initial archive filename mismatch')
            else:
                require(row['archive'] == archive, 'full archive key mismatch')
                path = WORK / 'followup-cache-full' / archive
            reused.append({'module': module, 'archive': archive, 'path': str(path),
                           'url': row['url'], 'bytes': row['bytes'], 'sha256': row['sha256'],
                           'provenance': provenance})
    manifest_path = CHECKPOINT / 'source-stage/lake-manifest.json'
    private_receipt_path = CHECKPOINT / 'private-packages/PrivatePackageRoots.json'
    manifest = read(manifest_path)
    private = {r['name']: r for r in read(private_receipt_path)['packages']}
    pins = []
    for row in manifest['packages']:
        p = CHECKPOINT / 'private-packages' / row['name']
        observed = subprocess.check_output(['git', '-C', str(p), 'rev-parse', 'HEAD'], text=True).strip()
        tree = subprocess.check_output(['git', '-C', str(p), 'rev-parse', 'HEAD^{tree}'], text=True).strip()
        require(observed == row['rev'] == private[row['name']]['expected_revision'], 'package pin mismatch')
        require(tree == private[row['name']]['tree'], 'package tree mismatch')
        pins.append({'name': row['name'], 'revision': row['rev'], 'url': row['url'],
                     'source_root': str(p), 'observed_head': observed, 'tree': tree,
                     'cached_modules': sum(PACKAGES[m.split('.')[0]] == row['name'] for m in cone),
                     'prior_tracked_blob_census_sha256': private[row['name']]['raw_tracked_blob_census_sha256']})
    require(len(pins) == 9 and next(p for p in pins if p['name'] == 'mathlib')['revision'] == MATHLIB_PIN,
            'package population mismatch')
    inputs = [OLD / n for n in ('full-package-cone.jsonl', 'full-package-existing.json',
        'missing-cache-acquisition.json', 'missing-cache-unpack.json',
        'full-cache-acquisition.json', 'full-cache-acquisition.jsonl', 'full-cache-unpack.json',
        'workspace-cache-relocation.json', 'cache-storage-consolidation.json')]
    inputs += [manifest_path, private_receipt_path, CHECKPOINT / 'source-stage/lean-toolchain']
    receipt = {'schema': 'OFFICIAL_PACKAGE_VIEW_PLAN_V1', 'status': 'PREPARED',
               'module_counts': {'total': 9031, 'reused_official_objects': 4885,
                                 'reextract_official_archives': 143, 'fresh_official_archives': 4003},
               'endpoint': ENDPOINT, 'inputs': [identity(p) for p in inputs], 'package_pins': pins,
               'archive_key_census': identity(OLD / 'full-package-cone.jsonl'),
               'extractor': identity(LEANTAR), 'script': identity(__file__),
               'source_changes': False, 'lean_processes': 0, 'independent_dependency_rebuild': False}
    write_lines(EVIDENCE / 'reused-archives.expected.jsonl', sorted(reused, key=lambda x: x['module']))
    write_lines(EVIDENCE / 'additional-modules.jsonl', [cone[m] for m in sorted(additional)])
    write_lines(EVIDENCE / 'module-census.input.jsonl', [cone[m] for m in sorted(cone)])
    receipt['derived_controls'] = [identity(EVIDENCE / name) for name in (
        'reused-archives.expected.jsonl', 'additional-modules.jsonl', 'module-census.input.jsonl')]
    write(EVIDENCE / 'plan.json', receipt)
    print(json.dumps({'status': 'PREPARED', **receipt['module_counts']}), flush=True)


def verify_plan():
    plan = read(EVIDENCE / 'plan.json')
    for item in plan['inputs'] + plan['derived_controls']:
        require(identity(item['path']) == item, 'input receipt changed: ' + item['path'])
    require(identity(LEANTAR) == plan['extractor'], 'extractor changed')
    require(identity(__file__) == plan['script'], 'preparation script changed')
    return plan


def authenticate_archive_bindings(rows):
    """Rebind actual archive rows directly to the pinned original census and receipts."""
    frozen = by_module(lines(OLD / 'full-package-cone.jsonl'))
    initial = by_module(read(OLD / 'missing-cache-acquisition.json')['files'])
    full = by_module(lines(OLD / 'full-cache-acquisition.jsonl'))
    actual = by_module(rows)
    require(set(actual) == set(frozen) and len(actual) == 9031, 'archive module set differs from frozen census')
    for module, row in actual.items():
        archive = frozen[module]['archive']
        require(row['archive'] == archive, 'archive key differs from frozen census: ' + module)
        require(row['url'] == ENDPOINT + archive, 'archive URL differs from frozen key')
        if module in initial:
            expected = initial[module]
            path, provenance = expected['path'], 'initial-143'
        elif module in full:
            expected = full[module]
            path, provenance = str(WORK / 'followup-cache-full' / archive), 'full-4885'
        else:
            expected = None
            path, provenance = str(CACHE / archive), 'additional-4003'
        require(row['path'] == path and row['provenance'] == provenance,
                'archive path or provenance differs from frozen partition')
        if expected is not None:
            require(row['sha256'] == expected['sha256'] and row['bytes'] == expected['bytes'],
                    'reused archive differs from original acquisition receipt')
        require(Path(path).stat().st_size == row['bytes'] and sha(path) == row['sha256'],
                'archive bytes differ from acquisition receipt: ' + module)
    return frozen


async def acquire_async():
    import httpx
    verify_plan()
    require(not CACHE.exists(), 'fresh acquisition requires an absent cache directory; unrecorded cache reuse is forbidden')
    CACHE.mkdir()
    rows = lines(EVIDENCE / 'additional-modules.jsonl')
    start = time.monotonic()
    results, errors = [], []
    gate = asyncio.Semaphore(40)
    limits = httpx.Limits(max_connections=40, max_keepalive_connections=40, keepalive_expiry=120)
    with (EVIDENCE / 'additional-acquisition.jsonl').open('w') as stream:
        async with httpx.AsyncClient(limits=limits, timeout=40, follow_redirects=True,
                                    proxy=os.environ['https_proxy'], trust_env=False) as client:
            async def get(row):
                async with gate:
                    path = CACHE / row['archive']
                    url = ENDPOINT + row['archive']
                    started = time.monotonic()
                    error = None
                    for attempt in range(3):
                        try:
                            response = await client.get(url)
                            response.raise_for_status()
                            require(str(response.url) == url, 'unexpected final archive URL')
                            data = response.content
                            temp = path.with_suffix('.ltar.part')
                            temp.write_bytes(data)
                            temp.replace(path)
                            item = {'module': row['module'], 'archive': row['archive'], 'url': url,
                                    'path': str(path), 'bytes': len(data),
                                    'sha256': hashlib.sha256(data).hexdigest(),
                                    'seconds': time.monotonic() - started,
                                    'provenance': 'additional-4003'}
                            stream.write(json.dumps(item, sort_keys=True, separators=(',', ':')) + '\n')
                            stream.flush()
                            results.append(item)
                            if len(results) % 400 == 0:
                                print(json.dumps({'downloaded': len(results), 'required': len(rows),
                                                  'seconds': time.monotonic() - start}), flush=True)
                            return
                        except Exception as exc:
                            error = repr(exc)
                            if isinstance(exc, httpx.HTTPStatusError) and exc.response.status_code == 404:
                                break
                    errors.append({'module': row['module'], 'archive': row['archive'], 'error': error})
            await asyncio.gather(*(get(row) for row in rows))
    receipt = {'status': 'ARCHIVES_DOWNLOADED' if not errors else 'PARTIAL',
               'required': len(rows), 'downloaded': len(results),
               'bytes': sum(r['bytes'] for r in results), 'errors': errors,
               'seconds': time.monotonic() - start, 'independent_dependency_rebuild': False}
    write(EVIDENCE / 'additional-acquisition.json', receipt)
    print(json.dumps(receipt), flush=True)
    require(not errors and len(results) == 4003, 'archive acquisition incomplete')


def authenticate():
    verify_plan()
    start = time.monotonic()
    archives = lines(EVIDENCE / 'reused-archives.expected.jsonl') + lines(EVIDENCE / 'additional-acquisition.jsonl')
    frozen = authenticate_archive_bindings(archives)
    authenticated = []
    for row in sorted(archives, key=lambda x: x['module']):
        actual = identity(row['path'])
        require(actual['sha256'] == row['sha256'] and actual['bytes'] == row['bytes'],
                'official archive authentication failed: ' + row['module'])
        authenticated.append({**row, 'resolved_path': actual['resolved_path']})
    write_lines(EVIDENCE / 'archives.authenticated.jsonl', authenticated)
    cone = by_module(lines(EVIDENCE / 'module-census.input.jsonl'))
    require(cone == frozen, 'derived module census differs from authenticated original')
    official = {r['module'] for r in archives if r['provenance'] == 'full-4885'}
    expected = {}
    for module in official:
        for relative in relative_files(module)[0]:
            expected[relative] = module
    files = read(OLD / 'full-cache-unpack.json')['files']
    require(len(files) == len(expected) == 58620, 'official prior object count changed')
    require({r['relative'] for r in files} == set(expected), 'official prior file set differs from census')
    allowed = [CHECKPOINT / 'followup-package-objects', CHECKPOINT / 'full-package-objects']
    with (EVIDENCE / 'reused-objects.authenticated.jsonl').open('w') as stream:
        for index, row in enumerate(sorted(files, key=lambda x: x['relative']), 1):
            p = Path(row['path'])
            resolved = p.resolve(strict=True)
            require(any(resolved.is_relative_to(base) for base in allowed), 'prior object resolves outside official roots')
            actual = identity(p)
            require(actual['sha256'] == row['sha256'] and actual['bytes'] == row['bytes'],
                    'official object authentication failed: ' + row['relative'])
            module = expected[row['relative']]
            item = {**actual, 'relative': row['relative'], 'module': module,
                    'archive': cone[module]['archive'], 'provenance': 'full-4885'}
            stream.write(json.dumps(item, sort_keys=True, separators=(',', ':')) + '\n')
            if index % 12000 == 0:
                stream.flush()
                print(json.dumps({'authenticated_reused_objects': index, 'required': len(files),
                                  'seconds': time.monotonic() - start}), flush=True)
    receipt = {'status': 'EXISTING_OFFICIAL_ARCHIVES_AND_OBJECTS_AUTHENTICATED',
               'archives': 9031, 'reused_objects': 58620, 'reused_modules': 4885,
               'seconds': time.monotonic() - start, 'independent_dependency_rebuild': False}
    write(EVIDENCE / 'authentication.json', receipt)
    print(json.dumps(receipt), flush=True)


def unpack():
    verify_plan()
    archives = lines(EVIDENCE / 'archives.authenticated.jsonl')
    authenticate_archive_bindings(archives)
    rows = sorted([r for r in archives if r['provenance'] != 'full-4885'], key=lambda x: x['module'])
    require(len(rows) == 4146, 'fresh extraction module count mismatch')
    require(not OBJECTS.exists(), 'new object destination already exists')
    OBJECTS.mkdir()
    started = time.monotonic()
    batches = []
    removed_counts, removed_bytes = collections.Counter(), collections.Counter()
    with (EVIDENCE / 'unpack.log').open('wb') as log, (EVIDENCE / 'removed-reproducible-outputs.jsonl').open('w') as removed:
        for offset in range(0, len(rows), 100):
            batch = rows[offset:offset + 100]
            for row in batch:
                require(sha(row['path']) == row['sha256'], 'archive changed before extraction')
            argv = [str(LEANTAR), '-C', str(OBJECTS), '--jobs', '1', '-x', '-j', '-']
            payload = json.dumps([r['path'] for r in batch]).encode()
            t = time.monotonic()
            run = subprocess.run(argv, input=payload, stdout=log, stderr=subprocess.STDOUT, timeout=60)
            require(run.returncode == 0, 'leantar extraction failed')
            for row in batch:
                for relative in relative_files(row['module'])[1]:
                    p = OBJECTS / relative
                    require(p.is_file() and not p.is_symlink(), 'expected reproducible output missing')
                    kind = '.ilean.hash' if relative.endswith('.ilean.hash') else p.suffix
                    info = identity(p)
                    removed.write(json.dumps({**info, 'module': row['module'], 'relative': relative,
                                              'archive': row['archive'], 'removed_kind': kind},
                                             sort_keys=True, separators=(',', ':')) + '\n')
                    removed_counts[kind] += 1
                    removed_bytes[kind] += info['bytes']
                    p.unlink()
            batches.append({'offset': offset, 'count': len(batch), 'argv': argv,
                            'stdin_sha256': hashlib.sha256(payload).hexdigest(),
                            'exit_code': run.returncode, 'seconds': time.monotonic() - t})
            if (offset + len(batch)) % 500 == 0:
                print(json.dumps({'unpacked': offset + len(batch), 'required': len(rows),
                                  'seconds': time.monotonic() - started}), flush=True)
    expected = {relative: r for r in rows for relative in relative_files(r['module'])[0]}
    observed = {str(p.relative_to(OBJECTS)) for p in OBJECTS.rglob('*') if p.is_file() or p.is_symlink()}
    require(observed == set(expected), 'fresh retained file set differs from exact module census')
    with (EVIDENCE / 'fresh-objects.authenticated.jsonl').open('w') as stream:
        for relative in sorted(expected):
            row = expected[relative]
            p = OBJECTS / relative
            require(not p.is_symlink(), 'unexpected fresh object symlink')
            item = {**identity(p), 'relative': relative, 'module': row['module'],
                    'archive': row['archive'], 'provenance': row['provenance']}
            stream.write(json.dumps(item, sort_keys=True, separators=(',', ':')) + '\n')
    receipt = {'status': 'FRESH_OFFICIAL_OBJECTS_READY', 'modules': len(rows),
               'retained_objects': len(expected), 'batches': batches,
               'reproducible_outputs_removed_counts': dict(removed_counts),
               'reproducible_outputs_removed_bytes': dict(removed_bytes),
               'seconds': time.monotonic() - started, 'independent_dependency_rebuild': False}
    write(EVIDENCE / 'unpack.json', receipt)
    print(json.dumps({k: v for k, v in receipt.items() if k != 'batches'}), flush=True)


def assemble():
    plan = verify_plan()
    started = time.monotonic()
    existing_view = VIEW.exists()
    if existing_view:
        require(VIEW.is_dir() and not VIEW.is_symlink() and (EVIDENCE / 'receipt.json').is_file(),
                'existing view must have a prior completion receipt')
    else:
        VIEW.mkdir()
    archives = by_module(lines(EVIDENCE / 'archives.authenticated.jsonl'))
    frozen = authenticate_archive_bindings(list(archives.values()))
    cone = by_module(lines(EVIDENCE / 'module-census.input.jsonl'))
    require(cone == frozen, 'derived module census differs from authenticated original')
    objects = lines(EVIDENCE / 'reused-objects.authenticated.jsonl') + lines(EVIDENCE / 'fresh-objects.authenticated.jsonl')
    expected = {rel: module for module in cone for rel in relative_files(module)[0]}
    require(len(objects) == len(expected) == 108372, 'complete object count mismatch')
    require({r['relative'] for r in objects} == set(expected), 'complete object census mismatch')
    allowed = [OBJECTS, CHECKPOINT / 'followup-package-objects', CHECKPOINT / 'full-package-objects']
    per_module = collections.defaultdict(list)
    total_bytes = 0
    with (EVIDENCE / 'objects.jsonl').open('w') as stream:
        for index, row in enumerate(sorted(objects, key=lambda x: x['relative']), 1):
            source = Path(row['resolved_path'])
            require(any(source.is_relative_to(base) for base in allowed), 'view source outside official storage')
            require(source.is_file() and not source.is_symlink(), 'official source storage changed')
            require(source.stat().st_size == row['bytes'] and sha(source) == row['sha256'],
                    'object changed before view construction')
            require(expected[row['relative']] == row['module'], 'module/file binding mismatch')
            require(archives[row['module']]['archive'] == row['archive'], 'archive/object binding mismatch')
            dest = VIEW / row['relative']
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists() or dest.is_symlink():
                require(dest.is_symlink() and os.readlink(dest) == str(source), 'existing view link changed')
            else:
                dest.symlink_to(source)
            require(dest.resolve(strict=True) == source, 'view link mismatch')
            item = {**row, 'view_path': str(dest), 'view_link_target': str(source),
                    'archive_sha256': archives[row['module']]['sha256']}
            stream.write(json.dumps(item, sort_keys=True, separators=(',', ':')) + '\n')
            per_module[row['module']].append({'relative': row['relative'], 'sha256': row['sha256'], 'bytes': row['bytes']})
            total_bytes += row['bytes']
            if index % 24000 == 0:
                stream.flush()
                print(json.dumps({'view_objects': index, 'required': len(objects),
                                  'seconds': time.monotonic() - started}), flush=True)
    observed = {str(p.relative_to(VIEW)) for p in VIEW.rglob('*') if p.is_file() or p.is_symlink()}
    require(observed == set(expected), 'view file population mismatch')
    census = []
    for module in sorted(cone):
        require(len(per_module[module]) == 12, 'module object count mismatch')
        payload = json.dumps(sorted(per_module[module], key=lambda x: x['relative']), sort_keys=True,
                             separators=(',', ':')).encode()
        census.append({**cone[module], 'package': PACKAGES[module.split('.')[0]],
                       'archive_path': archives[module]['path'], 'archive_sha256': archives[module]['sha256'],
                       'provenance': archives[module]['provenance'], 'retained_object_count': 12,
                       'retained_object_bytes': sum(x['bytes'] for x in per_module[module]),
                       'retained_object_manifest_sha256': hashlib.sha256(payload).hexdigest()})
    write_lines(EVIDENCE / 'module-census.jsonl', census)
    artifacts = [EVIDENCE / n for n in ('prepare_official_view.py', 'plan.json', 'additional-modules.jsonl',
        'module-census.input.jsonl', 'reused-archives.expected.jsonl', 'additional-acquisition.json',
        'additional-acquisition.jsonl', 'archives.authenticated.jsonl', 'authentication.json',
        'reused-objects.authenticated.jsonl', 'fresh-objects.authenticated.jsonl', 'unpack.json',
        'unpack.log', 'removed-reproducible-outputs.jsonl', 'objects.jsonl', 'module-census.jsonl',
        'hardening_controls.py', 'hardening-controls-normal.json', 'hardening-controls-optimized.json',
        'initial-script-run/preservation.json', 'initial-script-run/prepare_official_view.py',
        'initial-script-run/plan.json', 'initial-script-run/receipt.json') if (EVIDENCE / n).exists()]
    receipt = {'schema': 'OFFICIAL_PACKAGE_OBJECT_VIEW_V1', 'status': 'OFFICIAL_PACKAGE_VIEW_READY',
               'view_root': str(VIEW), 'fresh_object_root': str(OBJECTS),
               'module_count': len(census), 'archive_count': len(archives),
               'retained_object_count': len(objects), 'retained_object_bytes': total_bytes,
               'new_downloaded_archive_count': 4003, 'reextracted_prior_archive_count': 143,
               'reused_authenticated_module_count': 4885,
               'package_pins': plan['package_pins'], 'allowed_object_storage_roots': [str(p) for p in allowed],
               'borrowed_object_targets': 0, 'complete_census_checked': True,
               'archive_keys_rechecked_against_original_frozen_census': True,
               'existing_view_reverified_without_changing_links': existing_view,
               'artifacts': [identity(p) for p in artifacts], 'seconds': time.monotonic() - started,
               'source_changes': False, 'live_stage_changes': False, 'old_union_changes': False,
               'lean_processes': 0, 'independent_dependency_rebuild': False,
               'scope': 'Official keyed cache acquisition and authenticated object materialization only; no Lean qualification or independent dependency rebuild.',
               'cli_absence': 'Cli is pinned in the manifest but has zero modules in the exact Mathlib cache census.'}
    write(EVIDENCE / 'receipt.json', receipt)
    print(json.dumps({k: receipt[k] for k in ('status', 'module_count', 'archive_count',
          'retained_object_count', 'retained_object_bytes', 'borrowed_object_targets', 'seconds')}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=('prepare', 'acquire', 'authenticate', 'unpack', 'assemble'))
    args = parser.parse_args()
    EVIDENCE.mkdir(exist_ok=True)
    {'prepare': prepare, 'acquire': lambda: asyncio.run(acquire_async()),
     'authenticate': authenticate, 'unpack': unpack, 'assemble': assemble}[args.phase]()


if __name__ == '__main__':
    main()
