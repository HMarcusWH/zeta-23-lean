#!/usr/bin/env python3
"""Authenticate installed host Lean bytes against the exact official archive.

Uses the preserved streaming archive/link comparison primitives from S4Q, with
an explicit host-epoch profile. No archive is extracted or executable run here.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
HELPER = HERE.parents[1] / 's4q-review-20261209/authenticate_pinned_lean.py'
ARCHIVE_SHA256 = '48010c7d6264dc992574e9b0e09ece1f9c648e8f5106066b2cdb6834a6a60a6c'
ARCHIVE_BYTES = 574905502
ARCHIVE_ROOT = 'lean-4.33.0-rc2-linux'
RELEASE_URL = 'https://github.com/leanprover/lean4/releases/download/v4.33.0-rc2/lean-4.33.0-rc2-linux.tar.zst'
PROFILE = 'LEAN433RC2_BIN_SHARED_LIBRARIES_AND_LEAN_OBJECTS_V1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def authenticate(archive_path, root, out):
    spec = importlib.util.spec_from_file_location('preserved_runtime_comparison', HELPER)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    # Parameterize only the path profile used by the shared scanner. No source
    # or historical receipt is modified, and the old main() is never invoked.
    helper.ARCHIVE_ROOT = ARCHIVE_ROOT
    require(not archive_path.is_symlink() and archive_path.stat().st_size == ARCHIVE_BYTES,
            'host release archive byte count/kind differs')
    require(sha(archive_path) == ARCHIVE_SHA256, 'host release archive digest differs')
    root = root.resolve(strict=True)
    require(not out.exists() and root not in out.resolve().parents, 'output must be new and outside runtime')
    out.mkdir(parents=True)
    with archive_path.open('rb') as archive:
        catalog, hashes = {}, {}
        helper.scan_archive(archive, catalog, hashes)
        selected = {p:e for p,e in catalog.items() if helper.category(p) and e['kind'] != 'directory'}
        require({'bin/lean','bin/lake','lib/lean/Init.olean','lib/lean/Lean.olean'} <= set(selected),
                'host archive lacks core runtime members')
        targets = {p:helper.resolve_archive(p,catalog) for p in selected}
        extra = set(targets.values()) - set(hashes)
        if extra:
            helper.scan_archive(archive,catalog,hashes,extra)
        installed = helper.installed_inventory(root)
        require(set(installed) == set(selected), 'installed runtime has missing or extra selected files')
        records, stable = [], []
        for path in sorted(selected):
            target = targets[path]
            result, stamp = helper.compare_installed(root,path,selected[path],target,hashes[target])
            require('error' not in result, 'installed runtime mismatch: ' + path)
            stable.append(stamp)
            records.append({'path':path,'archive_sha256':hashes[target]['sha256'],
                            'archive_bytes':hashes[target]['bytes'],**result})
            if len(records) % 1000 == 0:
                print('HOST_RUNTIME_MEMBERS', len(records), flush=True)
    require(helper.installed_inventory(root) == installed, 'runtime inventory changed during authentication')
    for stamp in stable:
        require(helper.snapshot(stamp['path'].lstat()) == stamp['path_snapshot'] and
                helper.snapshot(stamp['resolved'].stat()) == stamp['target_snapshot'], 'runtime changed during authentication')
    require(sha(archive_path) == ARCHIVE_SHA256, 'release archive changed during authentication')
    members = out / 'runtime-members.jsonl'
    members.write_text(''.join(json.dumps(r,sort_keys=True)+'\n' for r in records))
    receipt = {'schema':'PR333_NATIVE_RUNTIME_AUTHENTICATION_V1','profile':PROFILE,'status':'PASS',
               'release_url':RELEASE_URL,'archive_sha256':ARCHIVE_SHA256,'archive_bytes':ARCHIVE_BYTES,
               'installed_root':str(root),'member_count':len(records),'members_sha256':sha(members),
               'verifier_sha256':sha(Path(__file__)),'comparison_helper_sha256':sha(HELPER),
               'proof_acceptance':False,
               'limitations':['Selected runtime bytes authenticated; external system libraries and sandbox not authenticated.',
                              'Static libraries, C sources and headers remain outside the selected profile.']}
    (out / 'runtime-receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    return receipt


def validate(receipt_path, installed_root):
    record = validate_bundle(receipt_path)
    require(Path(record['installed_root']).resolve() == installed_root.resolve(), 'executed runtime differs from authenticated runtime')
    members = receipt_path.with_name('runtime-members.jsonl')
    spec = importlib.util.spec_from_file_location('preserved_runtime_recheck', HELPER)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    installed = helper.installed_inventory(installed_root)
    seen = set()
    for line in members.read_text().splitlines():
        row = json.loads(line)
        path = installed_root / row['path']
        require(path.resolve().is_relative_to(installed_root.resolve()), 'escaped runtime member')
        seen.add(row['path'])
        require(sha(path) == row['archive_sha256'] == row['installed_sha256'], 'authenticated runtime member changed')
    require(seen == set(installed), 'runtime member denominator differs')
    return {'receipt_sha256':sha(receipt_path),'members_sha256':sha(members),'profile':PROFILE,'status':'PASS'}


def validate_bundle(receipt_path):
    """Revalidate copied authentication artifacts without requiring the old host.

    Actual runtime-to-archive matching occurs in authenticate()/validate().
    This verifies the retained profile, full member population and hashes for
    offline aggregation; it does not claim another runtime execution.
    """
    record = json.loads(receipt_path.read_bytes())
    require(record['schema'] == 'PR333_NATIVE_RUNTIME_AUTHENTICATION_V1' and record['status'] == 'PASS' and
            record['profile'] == PROFILE and record['archive_sha256'] == ARCHIVE_SHA256 and
            record['archive_bytes'] == ARCHIVE_BYTES, 'runtime authentication receipt profile differs')
    require(record['verifier_sha256'] == sha(Path(__file__)) and record['comparison_helper_sha256'] == sha(HELPER),
            'runtime authentication verifier source changed')
    members = receipt_path.with_name('runtime-members.jsonl')
    require(sha(members) == record['members_sha256'], 'runtime member manifest differs')
    seen = set()
    for line in members.read_text().splitlines():
        row = json.loads(line)
        path = Path(row['path'])
        require(row['path'] not in seen and not path.is_absolute() and '..' not in path.parts,
                'duplicate/escaped runtime member')
        seen.add(row['path'])
        require(row['archive_sha256'] == row['installed_sha256'] and
                len(row['archive_sha256']) == 64 and isinstance(row['archive_bytes'], int) and
                row['archive_bytes'] >= 0, 'runtime member authentication differs')
    require(len(seen) == record['member_count'] and
            {'bin/lean','bin/lake','lib/lean/Init.olean','lib/lean/Lean.olean'} <= seen,
            'runtime member denominator differs')
    return record


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--archive',type=Path,required=True)
    p.add_argument('--installed-root',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    print(json.dumps(authenticate(a.archive,a.installed_root,a.out),indent=2))


if __name__ == '__main__':
    main()
