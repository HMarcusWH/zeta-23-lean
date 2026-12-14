import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
const [repo,root]=process.argv.slice(2);
const mod=file=>import(pathToFileURL(join(repo,'companions','proof-runtime',file)));
const {planLinearProgramProof}=await mod('planner.mjs');
const {admitProof}=await mod('admission.mjs');
const {encodeProof}=await mod('verify.mjs');
for(let i=0;i<32;i++) {
  const dir=join(root,String(i));
  const bytes=x=>readFileSync(join(dir,x));
  const problem=JSON.parse(bytes('input.json'));
  const proof=Buffer.from(encodeProof(planLinearProgramProof(problem,{systems:2,reduceColumns:false})));
  writeFileSync(join(dir,'proof.json'),proof);
  const a=admitProof(proof,bytes('goal.json'));
  assert.equal(a.status,'established');
  writeFileSync(join(dir,'receipt.json'),JSON.stringify(a,null,2)+'\n');
  const b=admitProof(proof,bytes('changed.json'));
  assert.deepEqual([b.status,b.phase,b.code],['rejected','replay','TARGET_MISMATCH']);
}
console.log("Node accepted 32 and rejected 32.");
