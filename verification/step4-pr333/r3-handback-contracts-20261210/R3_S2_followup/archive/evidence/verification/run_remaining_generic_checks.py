from pathlib import Path
import hashlib, importlib.util, json, subprocess, sys

root = Path('/workspace/scratch/cc4fc96d5454')
evidence = root / 'work/followup/verification'
packet = root / 'work/verification/r2-probes/source'
q = root / 'repo/verification/step4-pr333/r2-integration-20261210/qualify.py'
sys.path.insert(0, str(q.parent))
spec = importlib.util.spec_from_file_location('r3_s2_remaining_checks', q)
qualify = importlib.util.module_from_spec(spec)
spec.loader.exec_module(qualify)
results = json.loads((evidence / 'generic-checks-results-revalidated.json').read_text())
plan = [('R2Probe/ControlExtraHypothesis.lean', 'R2Probe-ControlExtraHypothesis',
         'M27 exact elaborated type mismatch'),
        ('R2Probe/ControlImplicitBinder.lean', 'R2Probe-ControlImplicitBinder',
         'ANALYTIC binder signature mismatch'),
        ('R2Probe/ControlUniverseArity.lean', 'R2Probe-ControlUniverseArity',
         'M27 rigid universe arity mismatch'),
        ('R2Probe/CheckS2EndpointGeneric.lean', 'consumer-generic-repaired', None)]
for path, label, marker in plan:
    subprocess.run([sys.executable, str(evidence / 'run_narrow.py'), str(packet), path, label],
                   cwd=root, stdout=subprocess.DEVNULL)
    result = json.loads((evidence / (label + '.json')).read_text())
    log = Path(result['log']).read_text()
    try:
        qualify.check_command_result(result['exit_code'], log, reject=marker)
        passed, error = True, None
    except Exception as exc:
        passed, error = False, str(exc)
    results.append(dict(expected_exit=1 if marker else 0, required_marker=marker,
                        intended_check_passed=passed, classification_error=error,
                        classifier_sha256=hashlib.sha256(q.read_bytes()).hexdigest(), **result))
    (evidence / 'generic-completed-checks.json').write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps({'label': label, 'passed': passed, 'exit': result['exit_code']}), flush=True)
    if not passed:
        print(log[-6000:], flush=True)
        raise SystemExit(1)
roots = ['Zeta23.Step4Compression.Weighted.S2.eventual_residue_bound_of_strict_locations',
         'Zeta23.Step4Compression.Weighted.S2.strict_residue_majorant_tendsto_zero']
axioms = qualify.checks.check_stock_log((evidence / 'consumer-generic-repaired.log').read_text(), roots)
(evidence / 'generic-exact-axiom-result.json').write_text(json.dumps({
    'status': 'PASS_NARROW_EXACT_TYPES_BINDERS_AXIOMS_AND_COMPARATOR_CONTROLS',
    'roots': roots, 'axioms': axioms,
    'full_qualification': False, 'proof_acceptance': False,
    'original_semantic_s2_controls': 'NOT_RUN',
    'strict_composed_driver_execution': 'NOT_RUN'}, indent=2) + '\n')
print('GENERIC_NARROW_EXACT_CHECKS_PASS', flush=True)
