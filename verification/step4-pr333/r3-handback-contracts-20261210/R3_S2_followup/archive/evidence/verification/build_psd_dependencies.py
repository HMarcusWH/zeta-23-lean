from pathlib import Path
import json, os, shutil, subprocess, sys, tarfile, time

root = Path('/workspace/scratch/cc4fc96d5454')
evidence = root / 'work/followup/verification'
objects = Path('/tmp/r3-s2-followup-cc4f/objects')
plan = json.loads((evidence / 'psd-dependency-census.json').read_text())
missing = set(plan['missing'])
completed = []

def preserve():
    with tarfile.open(evidence / 'followup-owned-objects.tar.gz', 'w:gz') as archive:
        for path in objects.rglob('*'):
            if path.is_file() and not path.is_symlink():
                archive.add(path, arcname=str(path.relative_to(objects)))

for module in plan['order']:
    if module not in missing:
        continue
    mem = dict(line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())
    avail = int(mem['MemAvailable'].split()[0]) * 1024
    if avail < 2_500_000_000 or shutil.disk_usage('/tmp').free < 250_000_000:
        print(json.dumps({'status': 'STOP_RESOURCE_BUDGET', 'module': module,
                          'memory_available': avail, 'tmp_free': shutil.disk_usage('/tmp').free}), flush=True)
        preserve()
        sys.exit(3)
    row = plan['modules'][module]
    source = Path(row['source'])
    label = 'dependency-' + module
    args = [sys.executable, str(evidence / 'run_narrow.py'), row['source_root'],
            str(source.relative_to(row['source_root'])), label]
    if module.startswith('Mathlib.'):
        args += ['--mathlib']
    code = subprocess.run(args, cwd=root, stdout=subprocess.DEVNULL).returncode
    record = json.loads((evidence / (label + '.json')).read_text())
    completed.append(record)
    (evidence / 'psd-dependency-build-results.json').write_text(json.dumps(completed, indent=2) + '\n')
    print(json.dumps({'completed': len(completed), 'total': len(missing),
                      'module': module, 'exit_code': record['exit_code'],
                      'elapsed_seconds': record['elapsed_seconds']}), flush=True)
    if code != 0:
        print(Path(record['log']).read_text()[-4000:], flush=True)
        preserve()
        sys.exit(1)
    if len(completed) % 5 == 0:
        preserve()
preserve()
print(json.dumps({'status': 'LEAF_CONE_COMPLETED', 'count': len(completed)}), flush=True)
