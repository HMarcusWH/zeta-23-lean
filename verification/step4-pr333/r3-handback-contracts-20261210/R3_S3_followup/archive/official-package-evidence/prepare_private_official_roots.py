#!/usr/bin/env python3
"""Create exact private package sources through local Git object alternates only."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import time

BASE = Path('/workspace/library-files/r3-s3-followup-work-a579a155ea87')
EVIDENCE = BASE / 'official-package-evidence'
DEST = BASE / 'private-packages-official'
VIEW = BASE / 'official-package-view'
MANIFEST = BASE / 'source-stage/lake-manifest.json'
PREVIOUS = BASE / 'private-packages/PrivatePackageRoots.json'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def git(root, *args, binary=False):
    return subprocess.check_output(['git', '-C', str(root), *args], text=not binary, stderr=subprocess.STDOUT)


def main():
    started = time.monotonic()
    require(not DEST.exists(), 'new private source root already exists')
    manifest = json.loads(MANIFEST.read_text())
    previous = json.loads(PREVIOUS.read_text())
    prior = {row['name']: row for row in previous['packages']}
    official = json.loads((EVIDENCE / 'receipt.json').read_text())
    require(official['status'] == 'OFFICIAL_PACKAGE_VIEW_READY' and official['module_count'] == 9031,
            'official view is not fully released')
    require(sha(MANIFEST) == previous['lock_manifest_sha256'], 'compact lock manifest differs from prior authenticated preparation')
    official_pins = {row['name']: row['revision'] for row in official['package_pins']}
    require({row['name']: row['rev'] for row in manifest['packages']} == official_pins,
            'official view package pins differ from source lock')
    DEST.mkdir()
    records = []
    with (DEST / 'TrackedBlobCensus.jsonl').open('w') as census:
        for package in manifest['packages']:
            name, pin = package['name'], package['rev']
            root = DEST / name
            old = prior[name]
            borrowed = Path(old['borrowed_source'])
            common = Path(git(borrowed, 'rev-parse', '--git-common-dir').strip())
            if not common.is_absolute():
                common = borrowed / common
            common = common.resolve()
            alternate = common / 'objects'
            require(str(alternate) in old['shared_object_alternates'], 'alternate source differs from authenticated prior preparation')
            root.mkdir()
            subprocess.run(['git', 'init', '--quiet', str(root)], check=True)
            info = root / '.git/objects/info'
            info.mkdir(exist_ok=True)
            (info / 'alternates').write_text(str(alternate) + '\n')
            if (common / 'shallow').is_file():
                shutil.copyfile(common / 'shallow', root / '.git/shallow')
            git(root, 'config', 'core.autocrlf', 'false')
            git(root, 'config', 'gc.auto', '0')
            git(root, 'remote', 'add', 'origin', package['url'])
            require(git(root, 'cat-file', '-t', pin).strip() == 'commit', 'locked object is not a commit')
            git(root, '-c', 'advice.detachedHead=false', 'checkout', '--quiet', '--detach', pin)
            head = git(root, 'rev-parse', 'HEAD').strip()
            tree = git(root, 'rev-parse', 'HEAD^{tree}').strip()
            require(head == pin == old['expected_revision'], 'private package HEAD differs from pin')
            require(tree == old['tree'], 'private package tree differs from authenticated prior tree')
            count, logical, blob_hasher = 0, 0, hashlib.sha256()
            for entry in git(root, 'ls-files', '--stage', '-z', binary=True).split(b'\0'):
                if not entry:
                    continue
                metadata, relative_bytes = entry.split(b'\t', 1)
                mode, expected_blob, stage = metadata.decode().split()
                require(stage == '0', 'unmerged index entry')
                relative = os.fsdecode(relative_bytes)
                path = root / relative
                s = path.lstat()
                if mode == '120000':
                    require(stat.S_ISLNK(s.st_mode), 'tracked symlink type differs')
                    data = os.fsencode(os.readlink(path))
                elif mode in ('100644', '100755'):
                    require(stat.S_ISREG(s.st_mode), 'tracked regular file type differs')
                    require(bool(s.st_mode & 0o111) == (mode == '100755'), 'tracked executable bit differs')
                    data = path.read_bytes()
                else:
                    raise RuntimeError('unexpected tracked Git mode ' + mode)
                observed_blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
                require(observed_blob == expected_blob, 'raw worktree bytes differ from pinned blob: ' + str(path))
                item = {'package': name, 'relative_path': relative, 'mode': mode, 'blob': expected_blob,
                        'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}
                encoded = json.dumps(item, sort_keys=True, separators=(',', ':')) + '\n'
                census.write(encoded)
                blob_hasher.update(encoded.encode())
                count += 1
                logical += len(data)
            require(git(root, 'diff', '--name-only', 'HEAD').strip() == '', 'private tracked diff is not clean')
            require(git(root, 'status', '--porcelain', '--untracked-files=all').strip() == '', 'private source status is not clean')
            require(not list((root / '.git/objects/pack').iterdir()), 'a Git pack was copied')
            loose = [p for p in (root / '.git/objects').rglob('*') if p.is_file() and p != info / 'alternates']
            require(not loose, 'unexpected private Git object copies')
            target = VIEW / '.lake/build/lib/lean' if name == 'mathlib' else VIEW / '.lake/packages' / name / '.lake/build/lib/lean'
            link = root / '.lake/build/lib/lean'
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(target)
            require(target.is_dir() or name == 'Cli', 'package object target unexpectedly absent')
            records.append({'name': name, 'root': str(root), 'expected_revision': pin, 'observed_head': head,
                            'tree': tree, 'origin_url': package['url'], 'borrowed_source': str(borrowed),
                            'shared_object_alternates': [str(alternate)], 'git_pack_copies': 0,
                            'raw_tracked_blob_comparisons': count, 'raw_tracked_logical_bytes': logical,
                            'raw_tracked_blob_census_sha256': blob_hasher.hexdigest(),
                            'build_object_link': str(link), 'build_object_target': str(target),
                            'build_object_target_exists': target.is_dir()})
            print(json.dumps({'package': name, 'raw_blob_comparisons': count, 'head': head}), flush=True)
    package_links = DEST / 'mathlib/.lake/packages'
    package_links.mkdir(parents=True, exist_ok=True)
    for row in records:
        if row['name'] != 'mathlib':
            (package_links / row['name']).symlink_to(Path(row['root']))
    for row in records:
        root = Path(row['root'])
        row['full_status_porcelain'] = git(root, 'status', '--porcelain', '--untracked-files=all')
        require(row['full_status_porcelain'] == '', 'generated private links are not ignored')
        row['tracked_git_diff_clean'] = git(root, 'diff', '--name-only', 'HEAD') == ''
        require(row['tracked_git_diff_clean'], 'private package source changed after linking')
    allocated = 0
    regular_count, symlink_count = 0, 0
    for directory, dirs, names in os.walk(DEST, followlinks=False):
        for name in names + [name for name in dirs if (Path(directory) / name).is_symlink()]:
            path = Path(directory) / name
            s = path.lstat()
            allocated += s.st_blocks * 512
            if stat.S_ISLNK(s.st_mode):
                symlink_count += 1
            elif stat.S_ISREG(s.st_mode):
                regular_count += 1
    result = {'schema': 'PRIVATE_OFFICIAL_PACKAGE_ROOTS_V1', 'status': 'SOURCE_CLEAN_PRIVATE_OFFICIAL_ROOTS_PREPARED',
              'private_root': str(DEST), 'created_unix_ns': time.time_ns(), 'seconds': time.monotonic() - started,
              'lock_manifest': str(MANIFEST), 'lock_manifest_sha256': sha(MANIFEST),
              'previous_source_receipt': str(PREVIOUS), 'previous_source_receipt_sha256': sha(PREVIOUS),
              'official_object_receipt': str(EVIDENCE / 'receipt.json'), 'official_object_receipt_sha256': sha(EVIDENCE / 'receipt.json'),
              'tracked_blob_census': str(DEST / 'TrackedBlobCensus.jsonl'), 'tracked_blob_census_sha256': sha(DEST / 'TrackedBlobCensus.jsonl'),
              'packages': records, 'missing_object_targets': ['Cli'], 'allocated_bytes_before_report': allocated,
              'regular_files_before_report': regular_count, 'symlinks_before_report': symlink_count,
              'existing_source_mutations': 0, 'private_source_checkouts_created': len(records), 'source_edits': 0,
              'git_packs_copied': 0, 'network_fetches': 0, 'lean_processes': 0, 'live_stage_touched': False,
              'independent_dependency_rebuild': False,
              'method': 'Fresh git init; explicit local object alternates and shallow boundary copies; exact detached checkout; raw blob/mode checks; new private package links to the authenticated official object view.'}
    (DEST / 'PrivatePackageRoots.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({k: result[k] for k in ('status', 'private_root', 'private_source_checkouts_created',
          'allocated_bytes_before_report', 'git_packs_copied', 'seconds')}), flush=True)


if __name__ == '__main__':
    main()
