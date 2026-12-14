// Pass the pinned Encabulator checkout as argument one.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
const root = process.argv[2] ?? fileURLToPath(new URL('../../engine/repo', import.meta.url));
const dir = resolve(root, 'companions', 'proof-runtime');
const {verifyConvexQuadraticMinimum} = await import(
  pathToFileURL(resolve(dir, 'domains', 'certificates.mjs')));
const path = fileURLToPath(new URL('enclosures.py', import.meta.url));
const cases = JSON.parse(execFileSync('python3', ['-I', path], {maxBuffer: 8*1024*1024}));
let accepted = 0, rejected = 0, hits = 0, jointHits = 0;
for (const {n, hits: indices, joint, certificates} of cases) {
  hits += indices.length;
  jointHits += joint.length;
  for (const {hessian, lower, diagonal, point, multiplier} of certificates) {
    const endpoint = Array(n).fill('0');
    endpoint[n-1] = '1';
    const problem = {hessian, linear: Array(n).fill('0'),
      equalities: [endpoint], equalityBounds: ['1'], inequalities: [], inequalityBounds: []};
    const witness = {factor: {lower, diagonal}, point,
      equalityMultipliers: [multiplier], inequalityMultipliers: []};
    assert(diagonal.every(x => /^[1-9]/.test(x)));
    assert(verifyConvexQuadraticMinimum(problem, witness));
    ++accepted;
    assert(!verifyConvexQuadraticMinimum(problem, {...witness, equalityMultipliers:['0']}));
    ++rejected;
  }
}
assert.equal(accepted, 44);
assert.equal(hits, 82);
assert.equal(jointHits, 0);
console.log(JSON.stringify({meshes:cases.length, accepted, rejected, hits, jointHits}));
