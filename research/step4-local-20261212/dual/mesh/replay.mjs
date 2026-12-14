import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,readdirSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
const [repo,root]=process.argv.slice(2);
const mod=file=>import(pathToFileURL(join(repo,'companions','proof-runtime',file)));
const {planLinearProgramProof}=await mod('planner.mjs');
const {admitProof}=await mod('admission.mjs');
const {encodeProof}=await mod('verify.mjs');
let established=0,rejected=0;
for(const name of readdirSync(root).sort()) {
  const dir=join(root,name);
  const bytes=x=>readFileSync(join(dir,x));
  const problem=JSON.parse(bytes('lp.input.json'));
  const proof=Buffer.from(encodeProof(planLinearProgramProof(problem,{systems:2,reduceColumns:false})));
  writeFileSync(join(dir,'lp.proof.json'),proof);
  const admission=admitProof(proof,bytes('lp.goal.json'));
  assert.equal(admission.status,'established',name);
  writeFileSync(join(dir,'lp.admission.json'),JSON.stringify(admission,null,2)+'\n');
  established++;
  for(const file of readdirSync(dir).filter(x=>x.endsWith('.changed.json'))) {
    const bad=admitProof(proof,bytes(file));
    assert.deepEqual([bad.status,bad.phase,bad.code],['rejected','replay','TARGET_MISMATCH']);
    rejected++;
  }
}
console.log('Node admission',{established,rejected});
writeFileSync(join(root,'..','node.json'),JSON.stringify({established,rejected})+'\n');
