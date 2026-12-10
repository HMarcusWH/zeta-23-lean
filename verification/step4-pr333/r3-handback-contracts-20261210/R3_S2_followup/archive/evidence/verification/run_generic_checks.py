from pathlib import Path
import json, subprocess, sys

root = Path('/workspace/scratch/cc4fc96d5454')
evidence = root / 'work/followup/verification'
packet = root / 'work/verification/r2-probes/source'
manifest = json.loads((packet.parent / 'probe-source-manifest.json').read_text())
results = []

def compile(source_root, source, label, expected=0, marker=None):
    code = subprocess.run([sys.executable, str(evidence / 'run_narrow.py'),
        str(source_root), source, label], cwd=root, stdout=subprocess.DEVNULL).returncode
    result = json.loads((evidence / (label + '.json')).read_text())
    log = Path(result['log']).read_text()
    passed = result['exit_code'] == expected and (marker is None or marker in log)
    results.append(dict(label=label, expected_exit=expected, required_marker=marker,
                        intended_check_passed=passed, **result))
    (evidence / 'generic-checks-results.json').write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps({'label': label, 'exit': result['exit_code'], 'passed': passed,
                      'elapsed_seconds': result['elapsed_seconds']}), flush=True)
    if not passed:
        print(log[-6000:], flush=True)
        raise SystemExit(1)

compile(packet, 'R2Expected/F017.lean', 'fixture-generic-packet')
compile(root / 'repo', 'Zeta23/Step4Compression/Weighted/S2/EndpointResidueControl.lean',
        'candidate-generic-repaired')
for module in manifest['compilation_order']['3_positive_then_negative_comparator_controls']:
    path = module.replace('.', '/') + '.lean'
    item = manifest['files']['source/' + path]
    compile(packet, path, module.replace('.', '-'), item['expected_exit'],
            item.get('required_rejection_marker'))
compile(packet, 'R2Probe/CheckS2EndpointGeneric.lean', 'consumer-generic-repaired')
print('NARROW_GENERIC_CHECKS_COMPLETED', flush=True)
