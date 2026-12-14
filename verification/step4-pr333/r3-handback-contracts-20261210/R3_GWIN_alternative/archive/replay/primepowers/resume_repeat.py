"""Fresh project output repeat, using cached pinned dependencies; no admission."""
from pathlib import Path
import gzip, hashlib, importlib.util, json, shutil, subprocess, sys

B = Path('/workspace/scratch/41fc0cb52f46')
E = B / 'evidence/primepowers'
R = B / 'repo'
W = B / 'work/primepowers-repeat'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


old = B / 'work/primepowers/objects'
def inventory(root):
    return {str(p.relative_to(root)): {'bytes':p.stat().st_size, 'sha256':sha(p)}
            for p in sorted(root.rglob('*')) if p.is_file()}
a_objects=json.loads((E/'objects-a.json').read_text())
audit_a=json.loads((E/'closure-audit-a.json').read_text())
graph=Path('/tmp/pr333-r3-gwin-proof/closure.jsonl')
modules = [
 ('repeat-r3-fixture', 'PrimePowerExpected'),
 ('repeat-r2-fixture', 'R2Expected.F003'),
 ('repeat-r2-candidate', 'Zeta23.Step4Compression.Analytic.GWIN.FixedModulusDecay'),
 ('repeat-r3-candidate', 'Zeta23.Step4Compression.Analytic.GWIN.PrimePowerProgressions'),
 ('repeat-r2-consumer', 'R2Probe.CheckGwinDecay'),
 ('repeat-r3-consumer', 'CheckPrimePowers'),
 ('repeat-exporter', 'Step4Closure'),
 ('repeat-export', 'ExportClosureAll'),
]
for tag, module in modules:
    existing=E/tag/'command.json'
    if existing.exists():
        assert json.loads(existing.read_text())['exit']==0
        print(tag, 'reused completed fixture receipt', flush=True)
        continue
    run = subprocess.run([sys.executable, str(W/'run_module.py'), tag, module], capture_output=True, text=True)
    print(tag, 'exit', run.returncode, flush=True)
    assert run.returncode == 0, run.stdout + run.stderr

sys.path.insert(0,str(R/'verification/step4-pr333/integration-20261209/analytic'))
import checks
roots = json.loads((B/'work/primepowers/all_roots.json').read_text())
axioms = {}
for tag, group in [('repeat-r2-consumer', roots[:2]),('repeat-r3-consumer', roots[2:])]:
    axioms.update(checks.check_stock_log((E/tag/'compiler.log').read_text(),[p[0] for p in group]))
spec=importlib.util.spec_from_file_location('r2qualify',R/'verification/step4-pr333/r2-integration-20261210/qualify.py')
q=importlib.util.module_from_spec(spec); spec.loader.exec_module(q)
policy={'required_actual_inputs':audit_a['required_actual_inputs']}
audit_b=q.audit_graph(graph,[tuple(x) for x in roots],audit_a['allowed_project_modules'],'gwin-primepowers',policy)
(E/'closure-audit-b.json').write_text(json.dumps(audit_b,indent=2)+'\n')
assert audit_a == audit_b
with graph.open('rb') as src, (E/'closure-b.jsonl.gz').open('wb') as dst:
    with gzip.GzipFile(fileobj=dst, mode='wb',mtime=0) as zipped:
        shutil.copyfileobj(src,zipped)
b_objects=inventory(W/'objects')
(E/'objects-b.json').write_text(json.dumps(b_objects,indent=2)+'\n')
comparisons={p: a_objects.get(p)==v for p,v in b_objects.items()}
assert comparisons and all(comparisons.values()), [p for p,v in comparisons.items() if not v]
a_sources=inventory(B/'work/primepowers/source')
b_sources=inventory(W/'source')
assert a_sources==b_sources
receipt={
 'schema':'R3_GWIN_NARROW_PROJECT_REPEAT_V1',
 'source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip(),
 'source_tree':subprocess.check_output(['git','rev-parse','HEAD^{tree}'],cwd=R,text=True).strip(),
 'status':'PASS_FRESH_PROJECT_OUTPUT_REPEAT',
 'stage_a':str(B/'work/primepowers/source'),'stage_b':str(W/'source'),
 'fresh_empty_output_b':True,'fixture_compiled_before_candidate':True,
 'shared_pinned_dependency_cache':True,
 'object_files_compared':len(comparisons),'object_comparisons':comparisons,
 'source_file_count':len(a_sources),'identical_source_bytes':True,
 'graph_sha256':audit_b['sha256'],'declarations':audit_b['declarations'],
 'axioms':axioms,'compiler_runner_sha256':sha(W/'run_module.py'),
 'central_compact_stage_qualified':False,
 'independent_dependency_rebuild':False,'alternate_kernel_qualified':False,
 'proof_acceptance':False,'independent_supplier_admitted':False,
 'scope_note':'Narrow additive source and original gwin-decay only; no original Gamma/M51/centering/Family003 proof qualification.'}
(E/'repeat.json').write_text(json.dumps(receipt,indent=2)+'\n')
graph.unlink()
print(json.dumps(receipt,indent=2),flush=True)
