#!/usr/bin/env python3
"""Serial orchestration of the existing three S3 scopes at identical paths.

This script supplies no theorem/type/closure/checker policy. It calls the
authenticated existing drivers and compares their raw source/object/graph
identities after two fresh project builds. Cached packages remain cached.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from types import SimpleNamespace

REL = 'verification/step4-pr333/r3-s3-followup-20261210/'
QREL = 'verification/step4-pr333/r2-integration-20261210/qualify.py'
QSHA = 'b5ec797ad55fa7a1848ff9b6a32e32e7f0380851632b998af1dd0d5d0d9d04c7'
SCOPE = 's3-kernel-rank'
DISPOSITION = {'proof_acceptance': False, 'full_qualification': False,
               'independent_dependency_rebuild': 'NOT_PERFORMED',
               'original_unit_discharge': []}


def require(ok, message):
    if not ok:
        raise ValueError('S3_HOSTED_REPEAT: ' + message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def save(path, value):
    with Path(path).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')


def read(path):
    return json.loads(Path(path).read_text())


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def inventory(path):
    """Record bytes/modes and literal symlink targets without following links."""
    rows = {}
    for directory, dirs, files in os.walk(path, followlinks=False):
        parent = Path(directory)
        for name in sorted(dirs + files):
            item = parent / name
            relative = item.relative_to(path).as_posix()
            if item.is_symlink():
                rows[relative] = {'symlink': os.readlink(item)}
            elif item.is_file():
                rows[relative] = {'sha256': sha(item), 'bytes': item.stat().st_size,
                                  'mode': item.stat().st_mode & 0o777}
    return rows


def move(src, dst):
    require(src.exists() and not dst.exists(), 'nonexclusive archive/restore path')
    src.rename(dst)


class Run:
    def __init__(self, args):
        self.a = args
        self.repo, self.root = args.repo, args.out
        self.live = self.root / 'live'
        sys.path.insert(0, str(self.repo / REL))
        self.q = load('s3_twopass_unchanged_q', self.repo / QREL)
        require(sha(self.repo / QREL) == QSHA, 'unchanged R2 driver differs')
        self.direct = load('s3_twopass_direct', self.repo / (REL + 'direct4_qualify.py'))
        self.actual = load('s3_twopass_actual', self.repo / (REL + 'actual7_qualify.py'))
        self.origin = load('s3_twopass_origin', self.repo / (REL + 'origin87_qualify.py'))
        self.kernel = load('s3_twopass_kernel', self.repo / (REL + 'kernel_qualify.py'))
        self.narrow = self.direct.narrow
        self.q.identity(self.repo, args.head)
        # The workflow commit carries this orchestration, copies it before
        # detaching the exact proof source, and supplies its literal digest.
        # All mathematical/qualification drivers remain bound to source HEAD.
        require(sha(Path(__file__)) == args.orchestration_sha256,
                'orchestration differs from digest bound by workflow')
        require(not args.out.exists(), 'fresh orchestration output required')
        args.out.mkdir(parents=True)
        (self.root / 'archive').mkdir()
        (self.root / 'receipts').mkdir()
        shutil.copyfile(Path(__file__), self.root / 'receipts/hosted_twopass.py')
        save(self.root / 'receipts/orchestration-binding.json',
             {'source_head': args.head, 'orchestration_sha256': args.orchestration_sha256,
              'workflow_commit': os.environ.get('GITHUB_SHA'), **DISPOSITION})

    def cli(self, relative, *arguments):
        argv = [sys.executable, '-B', self.repo / relative, *arguments]
        print('ORCHESTRATE', ' '.join(map(str, argv)), flush=True)
        subprocess.run(list(map(str, argv)), cwd=self.repo, check=True)

    def common(self):
        return ['--repo', self.repo, '--head', self.a.head]

    def kargs(self, scope):
        folder = 'direct4' if scope == 's3-original-direct4' else 'actual7'
        return SimpleNamespace(repo=self.repo, head=self.a.head, scope=scope,
            stage=self.a.stage, evidence=self.live / folder, out=self.live / (folder + '-kernels'))

    def origin_args(self):
        return SimpleNamespace(repo=self.repo, head=self.a.head, stage=self.a.stage,
            direct_out=self.live / 'direct4', out=self.live / 'origin87')

    def prepare_packages(self):
        # Moving the one freshly acquired package directory gives both fresh
        # source stages a stable external target. No package bytes are edited.
        source = self.a.stage / '.lake/packages'
        shared = self.root / 'shared-packages'
        require(source.is_dir() and not source.is_symlink(), 'fresh hosted package directory required')
        for stage in (self.a.stage, self.a.kernel_stage):
            require(not any((stage / '.lake/build').rglob('*.olean*')), 'inherited project objects')
        source.rename(shared)
        source.symlink_to(shared, target_is_directory=True)
        kernel_packages = self.a.kernel_stage / '.lake/packages'
        require(kernel_packages.is_symlink(), 'expected prepared kernel package symlink')
        kernel_packages.unlink()
        kernel_packages.symlink_to(shared, target_is_directory=True)

    def fresh_m47(self):
        out, stage, q = self.live / 'kernel', self.a.kernel_stage, self.q
        before = q.verify_closure(self.repo, self.a.head, SCOPE, out, stage)
        argv = ['lake', 'env', 'bash', '-c',
            'export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker --fresh --verbose R2Probe.CheckS3KernelRank',
            '_', out / 'objects']
        text = q.Commands(stage, out).run('fresh-stock-kernel', argv)
        require(text.splitlines().count('replaying R2Probe.CheckS3KernelRank with --fresh') == 1,
                'exact M47 fresh marker missing or repeated')
        require(q.verify_closure(self.repo, self.a.head, SCOPE, out, stage) == before,
                'M47 prerequisite state changed during fresh replay')
        save(out / 'fresh-kernel.json', {'schema': 'S3_HOSTED_M47_FRESH_V1',
            'head': self.a.head, 'tree': before[0]['tree'], 'scope': SCOPE,
            'stock_sha256': sha(out / 'stock.json'), 'closure_sha256': sha(out / 'closure.json'),
            'command_sha256': sha(out / 'fresh-stock-kernel.command.json'), **DISPOSITION})

    def verify_m47_fresh(self):
        out = self.live / 'kernel'
        record = read(out / 'fresh-kernel.json')
        stock = read(out / 'stock.json')
        require(record == {'schema': 'S3_HOSTED_M47_FRESH_V1', 'head': self.a.head,
            'tree': stock['tree'], 'scope': SCOPE, 'stock_sha256': sha(out / 'stock.json'),
            'closure_sha256': sha(out / 'closure.json'),
            'command_sha256': sha(out / 'fresh-stock-kernel.command.json'), **DISPOSITION},
            'M47 fresh receipt changed')
        command = read(out / 'fresh-stock-kernel.command.json')
        argv = ['lake', 'env', 'bash', '-c',
            'export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker --fresh --verbose R2Probe.CheckS3KernelRank',
            '_', str(out / 'objects')]
        require(command['argv'] == argv and command['cwd'] == str(self.a.kernel_stage)
                and command['rejection_marker'] is None and command['kernel_rejection'] is False
                and command['log'] == 'fresh-stock-kernel.log', 'M47 fresh command differs')
        log = out / command['log']
        require(sha(log) == command['sha256'], 'M47 fresh log changed')
        text = log.read_text()
        self.q.check_command_result(command['exit_code'], text)
        require(text.splitlines().count('replaying R2Probe.CheckS3KernelRank with --fresh') == 1,
                'M47 fresh target not replayed')

    def pass_once(self, label):
        self.live.mkdir()
        common, source = self.common(), self.a.source_receipt
        kernel, direct, actual = [self.live / name for name in ('kernel', 'direct4', 'actual7')]
        kcommon = common + ['--scope', SCOPE, '--stage', self.a.kernel_stage, '--out', kernel]
        self.cli(QREL, 'stock', *kcommon, '--repeat', label, '--source-receipt', source,
                 '--runtime-receipt', self.a.runtime_receipt)
        self.cli(QREL, 'closure', *kcommon)
        self.cli(REL + 'narrow_s3_policy.py', 'enforce', *kcommon,
                 '--source-revisions', self.repo / (REL + 'SOURCE_REVISIONS.json'),
                 '--receipt', kernel / 'narrow-policy.json')
        self.fresh_m47()
        self.cli(QREL, 'alternate', *kcommon)
        dcommon = common + ['--stage', self.a.stage, '--out', direct]
        self.cli(REL + 'direct4_qualify.py', 'stock', *dcommon, '--source-receipt', source,
                 '--runtime-receipt', self.a.runtime_receipt)
        self.cli(REL + 'direct4_qualify.py', 'closure', *dcommon)
        self.cli(REL + 'origin87_qualify.py', 'run', *common, '--stage', self.a.stage,
                 '--direct-out', direct, '--out', self.live / 'origin87')
        self.cli(REL + 'actual7_qualify.py', 'stock', *common, '--stage', self.a.stage,
                 '--direct-out', direct, '--out', actual)
        self.cli(REL + 'actual7_qualify.py', 'closure', *common, '--stage', self.a.stage, '--out', actual)
        for scope in ('s3-original-direct4', 's3-actual-physical7'):
            args = self.kargs(scope)
            for phase in ('fresh', 'alternate'):
                self.cli(REL + 'kernel_qualify.py', phase, *common, '--scope', scope,
                         '--stage', args.stage, '--evidence', args.evidence, '--out', args.out)
        return self.verify_pass()

    def verify_pass(self):
        q, kernel = self.q, self.live / 'kernel'
        stock, _, _ = q.verify_closure(self.repo, self.a.head, SCOPE, kernel, self.a.kernel_stage)
        q.verify_alternate(kernel, stock)
        self.verify_m47_fresh()
        self.cli(REL + 'narrow_s3_policy.py', 'verify', *self.common(), '--scope', SCOPE,
                 '--stage', self.a.kernel_stage, '--out', kernel,
                 '--source-revisions', self.repo / (REL + 'SOURCE_REVISIONS.json'),
                 '--receipt', kernel / 'narrow-policy.json')
        self.direct.verify_closure(self.repo, self.a.head, self.a.stage, self.live / 'direct4')
        self.actual.verify_closure(self.repo, self.a.head, self.a.stage, self.live / 'actual7')
        self.origin.verify(self.origin_args())
        for scope in ('s3-original-direct4', 's3-actual-physical7'):
            args = self.kargs(scope)
            bound_q, binding, _ = self.kernel.route_context(args)
            self.kernel.verify_alternate_bound(bound_q, args, binding)
        fields = ('head', 'tree', 'scope', 'stage', 'environment', 'runtime', 'source_receipt_sha256',
                  'current_step4_sha256', 'packet_sources_sha256', 'axioms', 'retained_objects',
                  'project_object_sha256', 'project_source_sha256', 'fixture_before_candidate')
        stable = {'kernel_project_objects': self.direct.project_object_inventory(
            q, self.a.kernel_stage, stock['project_modules'])}
        for name in ('direct4', 'actual7'):
            record = read(self.live / name / (name + '-stock.json'))
            context = read(self.live / name / 'context.json')
            stable[name] = {key: record[key] for key in fields}
            stable[name]['exact_roots'] = context['roots']
            stable[name]['closure_raw_sha256'] = sha(self.live / name / (name + '-closure.jsonl'))
        stable['origins_raw_sha256'] = sha(self.live / 'origin87/origins.json')
        stable['origin_extra_objects'] = read(self.live / 'origin87/origin87.json')['additional_objects']
        return stable

    def archive(self, label, first=True):
        root = self.root / 'archive' / label
        if first:
            root.mkdir()
        for name, current in (('stage', self.a.stage), ('kernel-stage', self.a.kernel_stage), ('live', self.live)):
            expected = self.root / 'receipts' / (label + '-' + name + '-inventory.json')
            actual = inventory(current)
            if first:
                save(expected, actual)
            else:
                require(read(expected) == actual, 'rehydrated evidence changed: ' + name)
            move(current, root / name)
            require(inventory(root / name) == actual, 'archive changed bytes: ' + name)

    def copy_fresh_stages(self):
        for name, target in (('stage', self.a.stage), ('kernel-stage', self.a.kernel_stage)):
            archived = self.root / 'archive/a' / name
            shutil.copytree(archived, target, ignore=shutil.ignore_patterns('.lake', '.git'))
            (target / '.lake').mkdir()
            (target / '.lake/packages').symlink_to(self.root / 'shared-packages', target_is_directory=True)
            require(not any((target / '.lake/build').rglob('*.olean*')), 'fresh repeat inherited objects')
            self.q.source_receipt(target, self.a.source_receipt,
                                  self.q.identity(self.repo, self.a.head))

    def restore(self, label):
        for name, target in (('stage', self.a.stage), ('kernel-stage', self.a.kernel_stage), ('live', self.live)):
            source = self.root / 'archive' / label / name
            require(inventory(source) == read(self.root / 'receipts' / (label + '-' + name + '-inventory.json')),
                    'archived bytes changed: ' + name)
            move(source, target)

    def run(self):
        self.prepare_packages()
        first = self.pass_once('a')
        save(self.root / 'receipts/a-verified-raw-identities.json', first)
        self.archive('a')
        self.copy_fresh_stages()
        second = self.pass_once('b')
        save(self.root / 'receipts/b-verified-raw-identities.json', second)
        self.archive('b')
        self.restore('a')
        require(self.verify_pass() == first, 'first pass failed after same-path rehydration')
        self.archive('a', first=False)
        self.restore('b')
        require(self.verify_pass() == second, 'second pass failed after same-path rehydration')
        require(first == second, 'raw direct/actual/origin source/object/closure repeat differs')
        self.cli(QREL, 'compare', *self.common(), '--scope', SCOPE,
                 '--first', self.root / 'archive/a/live/kernel', '--second', self.live / 'kernel',
                 '--require-alternate', '--out', self.root / 'receipts/m47-repeat.json')
        save(self.root / 'receipts/two-pass.json', {'schema': 'S3_IDENTICAL_PATH_TWO_PASS_V1',
            'status': 'PASS_EXISTING_STOCK_CLOSURE_FRESH_ALTERNATE_AND_RAW_REPEAT_GATES',
            'head': self.a.head, 'tree': self.q.identity(self.repo, self.a.head)['tree'],
            'original_paths_rehydrated_and_reverified': True,
            'first_sha256': sha(self.root / 'receipts/a-verified-raw-identities.json'),
            'second_sha256': sha(self.root / 'receipts/b-verified-raw-identities.json'),
            'm47_repeat_sha256': sha(self.root / 'receipts/m47-repeat.json'),
            'cached_dependency_limitation': 'Pinned package sources and acquired cache; no independent rebuild.',
            **DISPOSITION})


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('repo', 'stage', 'kernel-stage', 'source-receipt', 'runtime-receipt', 'out'):
        parser.add_argument('--' + key, type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument('--head', required=True)
    parser.add_argument('--orchestration-sha256', required=True)
    args = parser.parse_args(argv)
    require(not os.environ.get('LEAN_PATH'), 'unset inherited LEAN_PATH')
    for path in (args.stage, args.kernel_stage, args.out):
        require(path != args.repo and args.repo not in path.parents, 'external stages/evidence required')
    require(len({args.stage, args.kernel_stage, args.out}) == 3, 'stage/evidence paths overlap')
    require(not any(a in b.parents for a in (args.stage, args.kernel_stage, args.out)
                    for b in (args.stage, args.kernel_stage, args.out) if a != b), 'nested stage/evidence paths')
    try:
        Run(args).run()
    except Exception as error:
        if args.out.exists() and not (args.out / 'failure.json').exists():
            save(args.out / 'failure.json', {'head': args.head, 'error': str(error), **DISPOSITION})
        raise


if __name__ == '__main__':
    main()
