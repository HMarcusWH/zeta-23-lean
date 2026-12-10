#!/usr/bin/env python3
"""Finish post-replay authentication after a monitored timeout; never rerun/relabel a checker."""
import importlib.util
import json
from pathlib import Path

root = Path('/workspace/scratch/a579a155ea87')
repo = root / 'zeta-23-lean'
head = '95ce9fd77b902fa0ad53393f87acb36ee4a7547c'
stage = Path('/workspace/library-files/r3-s3-followup-work-a579a155ea87/source-stage-kernel-b')
out = root / 'followup-evidence/kernel-qualified-a'
path = repo / 'verification/step4-pr333/r2-integration-20261210/qualify.py'
spec = importlib.util.spec_from_file_location('unchanged_m47_fresh_completion', path)
q = importlib.util.module_from_spec(spec)
spec.loader.exec_module(q)
q.require(q.sha(path) == 'b5ec797ad55fa7a1848ff9b6a32e32e7f0380851632b998af1dd0d5d0d9d04c7',
          'unchanged qualification driver differs')
original = root / 'followup-evidence/fresh_m47.py'
execution = root / 'followup-evidence/kernel-m47-fresh-stock-execution/execution.json'
execution_log = execution.with_name('command.log')
interrupted = json.loads(execution.read_text())
q.require(interrupted['termination'] == 'TIMEOUT_INTERRUPTED'
          and execution_log.read_text().splitlines() == ['START fresh-stock-kernel', 'PASS fresh-stock-kernel'],
          'interrupted command did not finish checker before post-verification')
command_path = out / 'fresh-stock-kernel.command.json'
command = json.loads(command_path.read_text())
argv = ['lake', 'env', 'bash', '-c',
        'export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker --fresh --verbose R2Probe.CheckS3KernelRank',
        '_', str(out / 'objects')]
log = out / 'fresh-stock-kernel.log'
q.require(command['argv'] == argv and command['cwd'] == str(stage)
          and command['exit_code'] == 0 and command['sha256'] == q.sha(log)
          and command['rejection_marker'] is None and command['kernel_rejection'] is False,
          'actual retained fresh replay command failed or differs')
q.require(log.read_text().splitlines() == ['replaying R2Probe.CheckS3KernelRank with --fresh'],
          'exact target marker differs')
bound = {p.name: q.sha(p) for p in [out / 'stock.json', out / 'closure.json',
          out / 'closure.jsonl', command_path, log, original, execution, execution_log]}
print('START retained-command-post-verification', flush=True)
verified = q.verify_closure(repo, head, 's3-kernel-rank', out, stage)
q.require(bound == {p.name: q.sha(p) for p in [out / 'stock.json', out / 'closure.json',
          out / 'closure.jsonl', command_path, log, original, execution, execution_log]},
          'retained evidence changed during resumed post-verification')
q.save(out / 'fresh-kernel.json', {
    'schema': 'S3_M47_FRESH_KERNEL_V1', 'status': 'PASS_FRESH_STOCK_KERNEL_REPLAY',
    'head': head, 'tree': verified[0]['tree'], 'scope': 's3-kernel-rank',
    'consumer': 'R2Probe.CheckS3KernelRank', 'stock_sha256': q.sha(out / 'stock.json'),
    'closure_sha256': q.sha(out / 'closure.json'), 'command_sha256': q.sha(command_path),
    'original_script_sha256': q.sha(original), 'completion_script_sha256': q.sha(Path(__file__)),
    'interruption_receipt_sha256': q.sha(execution),
    'completion': 'Original checker exited 0. Its before-check was complete; this continuation authenticates the same retained source, runtime, objects and closure after interrupted post-verification.',
    'proof_acceptance': False, 'full_qualification': False,
    'independent_dependency_rebuild': 'NOT_PERFORMED',
    'alternate_checker': 'SEPARATE_REQUIRED_GATE', 'original_unit_discharge': []})
print('PASS_FRESH_STOCK_KERNEL_REPLAY', flush=True)
