#!/usr/bin/env python3
"""Run the exact existing M47 consumer through the pinned fresh stock kernel."""
import importlib.util
import json
from pathlib import Path

repo = Path('/workspace/scratch/a579a155ea87/zeta-23-lean')
head = '95ce9fd77b902fa0ad53393f87acb36ee4a7547c'
stage = Path('/workspace/library-files/r3-s3-followup-work-a579a155ea87/source-stage-kernel-b')
out = Path('/workspace/scratch/a579a155ea87/followup-evidence/kernel-qualified-a')
path = repo / 'verification/step4-pr333/r2-integration-20261210/qualify.py'
spec = importlib.util.spec_from_file_location('r3_unchanged_m47_fresh_gate', path)
q = importlib.util.module_from_spec(spec)
spec.loader.exec_module(q)
q.require(q.sha(path) == 'b5ec797ad55fa7a1848ff9b6a32e32e7f0380851632b998af1dd0d5d0d9d04c7',
          'unchanged qualification driver differs')
before = q.verify_closure(repo, head, 's3-kernel-rank', out, stage)
argv = ['lake', 'env', 'bash', '-c',
        'export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker --fresh --verbose R2Probe.CheckS3KernelRank',
        '_', out / 'objects']
log = q.Commands(stage, out).run('fresh-stock-kernel', argv)
q.require(log.splitlines().count('replaying R2Probe.CheckS3KernelRank with --fresh') == 1,
          'exact fresh target marker missing or duplicated')
q.require(q.verify_closure(repo, head, 's3-kernel-rank', out, stage) == before,
          'source/runtime/object/closure context changed during fresh checking')
command = json.loads((out / 'fresh-stock-kernel.command.json').read_text())
q.require(command['argv'] == [str(x) for x in argv] and command['cwd'] == str(stage)
          and command['exit_code'] == 0 and command['sha256'] == q.sha(out / 'fresh-stock-kernel.log'),
          'fresh command/log binding differs')
q.save(out / 'fresh-kernel.json', {
    'schema': 'S3_M47_FRESH_KERNEL_V1', 'status': 'PASS_FRESH_STOCK_KERNEL_REPLAY',
    'head': head, 'tree': before[0]['tree'], 'scope': 's3-kernel-rank',
    'consumer': 'R2Probe.CheckS3KernelRank', 'stock_sha256': q.sha(out / 'stock.json'),
    'closure_sha256': q.sha(out / 'closure.json'),
    'command_sha256': q.sha(out / 'fresh-stock-kernel.command.json'),
    'script_sha256': q.sha(Path(__file__)), 'proof_acceptance': False,
    'full_qualification': False, 'independent_dependency_rebuild': 'NOT_PERFORMED',
    'alternate_checker': 'SEPARATE_REQUIRED_GATE', 'original_unit_discharge': []})
print('PASS_FRESH_STOCK_KERNEL_REPLAY')
