#!/usr/bin/env python3
"""Instrument an unchanged verification command; never turn a timeout into PASS."""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import time


def memory():
    keys = {'MemTotal', 'MemAvailable', 'Shmem', 'SwapTotal', 'SwapFree'}
    return {k: v.strip() for k, v in
            (line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())
            if k in keys}


def processes(parent):
    result, todo, seen = [], [parent], set()
    while todo:
        pid = todo.pop()
        if pid in seen:
            continue
        seen.add(pid)
        try:
            root = Path('/proc') / str(pid)
            raw = (root / 'stat').read_text()
            tail = raw[raw.rfind(')') + 2:].split()
            status = dict(line.split(':', 1) for line in (root / 'status').read_text().splitlines() if ':' in line)
            result.append({'pid': pid, 'comm': (root / 'comm').read_text().strip(),
                           'state': tail[0], 'major_faults': int(tail[9]),
                           'rss_kb': int(status.get('VmRSS', '0 kB').split()[0]),
                           'rss_anon_kb': int(status.get('RssAnon', '0 kB').split()[0]),
                           'rss_file_kb': int(status.get('RssFile', '0 kB').split()[0])})
            for task in (root / 'task').iterdir():
                try:
                    todo.extend(int(x) for x in (task / 'children').read_text().split())
                except (FileNotFoundError, PermissionError):
                    pass
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return result


def stop(process):
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cwd', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--timeout', type=float, required=True)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if not command:
        parser.error('command is empty')
    args.out.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    peak, samples, reason = {}, 0, 'COMPLETED'
    with (args.out / 'command.log').open('xb') as log, (args.out / 'resources.jsonl').open('x') as history:
        proc = subprocess.Popen(command, cwd=args.cwd, stdout=log, stderr=subprocess.STDOUT,
                                start_new_session=True)
        try:
            last_report = -30.0
            while proc.poll() is None:
                elapsed = time.monotonic() - start
                rows = processes(proc.pid)
                for row in rows:
                    key = str(row['pid'])
                    old = peak.get(key, {'rss_kb': 0, 'major_faults': 0})
                    peak[key] = {**row, 'rss_kb': max(old['rss_kb'], row['rss_kb']),
                                 'major_faults': max(old['major_faults'], row['major_faults'])}
                sample = {'seconds': elapsed, 'memory': memory(), 'processes': rows}
                history.write(json.dumps(sample, sort_keys=True) + '\n')
                history.flush()
                samples += 1
                if elapsed - last_report >= 30:
                    print(json.dumps({'seconds': round(elapsed, 1), 'memory': sample['memory'],
                                      'children': rows}, sort_keys=True), flush=True)
                    last_report = elapsed
                if elapsed >= args.timeout:
                    reason = 'TIMEOUT_INTERRUPTED'
                    stop(proc)
                    break
                time.sleep(1)
        except KeyboardInterrupt:
            reason = 'USER_OR_CONTROLLER_INTERRUPTED'
            stop(proc)
        code = proc.wait()
    record = {'argv': command, 'cwd': str(args.cwd.resolve()), 'exit_code': code,
              'termination': reason, 'seconds': time.monotonic() - start,
              'timeout_seconds': args.timeout, 'sample_count': samples,
              'sampled_process_maxima': list(peak.values()), 'ending_memory': memory(),
              'proof_acceptance': False,
              'scope': 'Execution/resource instrumentation only; semantic status comes from unchanged gate receipts.'}
    (args.out / 'execution.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'exit_code': code, 'termination': reason, 'seconds': record['seconds']}), flush=True)
    return code if reason == 'COMPLETED' else 124


if __name__ == '__main__':
    raise SystemExit(main())
