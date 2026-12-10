"""Import-header metadata census, explicitly not proof-dependency closure."""
from pathlib import Path
import json, re, hashlib, subprocess, os
OUT=Path('/workspace/scratch/41fc0cb52f46/evidence/family003')
STAGE=Path('/tmp/r3-gwin-family003-source/.family003')
ML=Path('/workspace/scratch/c6fe3a37a4fc/qualification/mathlib')
LIB={'OAI':STAGE/'upstream/lean','PrimeNumberTheoremAnd':STAGE/'PrimeNumberTheoremAnd','RellichKondrachov':STAGE/'rellich-kondrachov'}
record=json.loads((OUT/'source-rehearsal/upstream.json').read_text())
def imports(text):
    out=[]; level=0; i=0
    while i<len(text):
        if text.startswith('/-',i): level+=1;i+=2
        elif level and text.startswith('-/',i):level-=1;i+=2
        elif level:
            if text[i]=='\n':out.append('\n')
            i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    clean=''.join(out)
    return {m for line in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)',clean,re.M) for m in line.split() if m!='all'}
direct=set()
for m in record['source_modules']:
    p=LIB[m.split('.')[0]]/Path(*m.split('.')).with_suffix('.lean')
    assert hashlib.sha256(p.read_bytes()).hexdigest()==record['source_sha256'][m]
    direct.update(d for d in imports(p.read_text()) if d=='Mathlib' or d.startswith('Mathlib.'))
cache={}
def closure(seeds):
    todo=list(seeds); seen=set(); missing_sources=[]
    while todo:
        m=todo.pop()
        if m in seen:continue
        seen.add(m)
        p=ML/Path(*m.split('.')).with_suffix('.lean')
        if not p.exists():missing_sources.append(m);continue
        if m not in cache:cache[m]=imports(p.read_text())
        todo.extend(d for d in cache[m] if d=='Mathlib' or d.startswith('Mathlib.'))
    return sorted(seen), sorted(missing_sources)
result={'kind':'IMPORT_HEADER_CENSUS_NOT_PROOF_CLOSURE','mathlib_path':str(ML),'mathlib_commit':subprocess.check_output(['git','-C',str(ML),'rev-parse','HEAD'],text=True).strip(),'direct_mathlib_import_count':len(direct),'direct_mathlib_imports':sorted(direct),'proof_acceptance':False}
for name,seeds in [('external',direct),('gauss_sum',{'Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum'})]:
    modules,missing_sources=closure(seeds)
    missing=[m for m in modules if not (ML/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.olean')).is_file()]
    result[name]={'module_count':len(modules),'missing_source_count':len(missing_sources),'missing_sources':missing_sources,'missing_object_count':len(missing),'missing_objects':missing}
result['storage']={p:{'available_bytes':os.statvfs(p).f_bavail*os.statvfs(p).f_frsize,'total_bytes':os.statvfs(p).f_blocks*os.statvfs(p).f_frsize} for p in ['/workspace','/tmp']}
(OUT/'dependency-header-census.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print({k:v if k not in ['external','gauss_sum'] else {f:g for f,g in v.items() if not isinstance(g,list)} for k,v in result.items() if k!='direct_mathlib_imports'})
