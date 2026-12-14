// Run node checks.mjs /path/to/Riemann-Encabulator-2, using the revision
// pinned in Products.md. The default checkout is ../repo beside this folder.
import assert from 'node:assert/strict';
import {resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const root = process.argv[2] ?? fileURLToPath(new URL('../repo', import.meta.url));
const dir = resolve(root, 'companions', 'proof-runtime', 'domains');
const {verifyLinearProgram} = await import(pathToFileURL(resolve(dir, 'certificates.mjs')));
const {planLinearProgram} = await import(pathToFileURL(resolve(dir, 'linear-program.mjs')));

function mobius(m) {
  let sign = 1;
  for (let p = 2; p * p <= m; ++p) {
    if (m % p) continue;
    m /= p;
    if (m % p === 0) return 0;
    sign = -sign;
  }
  return m > 1 ? -sign : sign;
}
function gcd(a, b) {
  while (b > 0n) [a, b] = [b, a % b];
  return a;
}
function valuation(a, p) {
  assert(a > 0n);
  let count = 0;
  while (a % BigInt(p) === 0n) {
    a /= BigInt(p);
    ++count;
  }
  return count;
}
function indices(n) {
  return Array.from({length: n}, (_, i) => i + 1);
}
function tri(x) {
  const d = Math.floor(x);
  return d * (d + 1) / 2;
}
const alpha = i => i * mobius(i) - (i % 2 === 0 ? 2 * i * mobius(i / 2) : 0);
const dot = (a, b) => a.reduce((acc, x, i) => acc + x * b[i], 0);
const wire = a => a.map(x => {
  assert(Number.isSafeInteger(x));
  return String(x);
});

function products(n, K) {
  const X = 2 * n;
  const m = i => Math.floor(X / i);
  const L = [1n], A = [1n], factorial = [1n], H = [1n];
  for (let i = 1; i <= X; i++) {
    const z = BigInt(i);
    L.push(L[i - 1] / gcd(L[i - 1], z) * z);
    A.push(A[i - 1] * L[i - 1]);
    factorial.push(factorial[i - 1] * z);
    H.push(H[i - 1] * z ** z);
  }
  const cells = [...new Set(indices(X).map(m))];
  const masses = new Map(), cost = new Map();
  const gap = Array(X).fill(0);
  let top = 1n, bottom = 1n;
  function price(base, exponent) {
    if (exponent >= 0) top *= base ** BigInt(exponent);
    else bottom *= base ** BigInt(-exponent);
  }
  for (const i of cells) {
    let divisor = 1n;
    for (const [q, B] of masses) divisor *= B ** BigInt(Math.floor(q / i));
    const B = factorial[m(i)] / divisor;
    assert.equal(divisor * B, factorial[m(i)]);
    assert.equal(B * L[m(i + 1)], L[m(i)]);
    masses.set(i, B);
  }
  for (let i = 1; i <= K; i++) price(H[m(i)], alpha(i));
  for (const q of cells) {
    const c = q === 1 ? 1 : -3, a = q === 1 ? -X : X;
    let R = c;
    for (let i = 1; i <= K; i++) R -= alpha(i) * tri(q / i);
    if (q <= K) assert.equal(R, 0);
    const t = R >= 0 ? m(q) : m(q + 1) + 1;
    for (let d = m(q + 1) + 1; d <= m(q); d++) {
      assert.equal(a + c * d, 4 * Math.max(n - d, 0) - (X - d));
      gap[d - 1] = R * (t - d);
      assert(gap[d - 1] >= 0);
    }
    cost.set(q, a + t * R);
    price(masses.get(q), cost.get(q));
  }
  const numerator = top * A[X], denominator = bottom * A[n] ** 4n;
  assert.equal(numerator % denominator, 0n);
  const ratio = numerator / denominator;
  if (K >= Math.sqrt(X)) assert.equal(ratio, 1n);
  let predicted = 1n;
  for (let d = 2; d <= X; ++d) predicted *= (L[d] / L[d - 1]) ** BigInt(gap[d - 1]);
  assert.equal(predicted, ratio);
  return {cells, m, cost, gap, factorial, H, ratio};
}

let lifted = 0, rejected = 0, optimized = 0;
function replay(n, K) {
  const {cells, m, cost, gap, factorial, H, ratio} = products(n, K);
  const asc = [...cells].reverse();
  const X = 2 * n, ds = indices(X);
  // Solve the transpose for the complete mass rows in (3).
  const u = new Map();
  for (const q of asc) {
    let value = cost.get(q);
    for (const [i, ui] of u) value -= Math.floor(q / i) * ui;
    u.set(q, value);
  }
  const rows = asc.map(i => ds.map(d => Math.floor(m(i) / d)));
  for (const i of indices(K)) rows.push(ds.map(d => d * tri(m(i) / d)));
  const objective = ds.map(d => (X - d) - 4 * Math.max(n - d, 0));
  const bases = asc.map(i => factorial[m(i)]).concat(indices(K).map(i => H[m(i)]));
  for (let p = 2; p <= X; ++p) {
    if (ds.some(d => 1 < d && d < p && p % d === 0)) continue;
    const x = ds.map(d => Number(d > 1 && BigInt(p) ** BigInt(valuation(BigInt(d), p)) === BigInt(d)));
    const rhs = bases.map(base => valuation(base, p));
    assert.deepEqual(rows.map(row => dot(row, x)), rhs);
    // The true point attains the augmented objective J + slack exactly.
    // Extra row is -gap.x + z = 0. Negate the maximized objective.
    const A = rows.map(row => row.concat(0));
    A.push(gap.map(a => -a).concat(1));
    const problem = {
      objective: wire(objective.concat(-1)),
      constraints: A.map(wire),
      rhs: wire(rhs.concat(0)),
    };
    const dual = [...u.values(), ...indices(K).map(alpha), 1].map(t => -t);
    const witness = {
      kind: 'optimal',
      primal: wire(x.concat(valuation(ratio, p))),
      dual: wire(dual),
    };
    assert(verifyLinearProgram(problem, witness));
    ++lifted;
    const damaged = {...witness, dual: wire(dual.slice(0, -1).concat(0))};
    assert(!verifyLinearProgram(problem, damaged));
    ++rejected;
    // Separately optimize the unaugmented valuation LP at small sizes.
    if (n <= 5) {
      const original = {objective: wire(objective), constraints: rows.map(wire), rhs: wire(rhs)};
      const result = planLinearProgram(original, {systems: 4096});
      assert.equal(result.status, 'verified');
      assert.equal(result.witness.kind, 'optimal');
      assert(verifyLinearProgram(original, result.witness));
      ++optimized;
    }
  }
}

function perturbation(k) {
  const N = 3 * k;
  const V = Array(N + 2).fill(0), v = [...V], Z = [...V], dY = [...V];
  const S = [0];
  for (let i = 1; i <= N; ++i) S.push(S[i - 1] + alpha(i));
  const ids = indices(Math.floor(k / 2)).map(i => k + i).sort((a, b) => S[a] - S[b]);
  const b = S[ids[Math.floor(ids.length / 2)]];
  for (let i = 0; i < Math.floor(ids.length / 2); ++i) {
    v[ids[i]] = -1;
    v[ids[ids.length - 1 - i]] = 1;
  }
  for (let i = N; i >= 1; --i) V[i] = v[i] + V[i + 1];
  for (let i = N; i >= 1; --i) {
    for (let j = 1; i * j <= N; ++j) Z[i] += j * mobius(j) * V[i * j];
    dY[i] = Z[i] - Z[i + 1];
    assert(Math.abs(dY[i]) * i ** 3 <= 4 * k ** 3);
  }
  for (let i = 1; i <= N; ++i) {
    let change = 0;
    for (let q = i; q <= N; ++q) change += tri(q / i) * dY[q];
    assert.equal(change, V[i]);
    if (i <= k) assert.equal(change, 0);
  }
  assert.equal(Z[1] - 4 * Z[2], ids.reduce((s, i) => s + Math.abs(S[i] - b), 0));
}

let pairs = 0, perturbations = 0;
for (let n = 1; n <= 90; ++n) {
  const choices = [1, Math.floor(Math.cbrt(n)), Math.min(n, Math.ceil(Math.sqrt(2 * n))), n];
  for (const K of new Set(choices)) {
    products(n, K);
    ++pairs;
  }
}
for (let n = 1; n <= 11; ++n) for (let K = 1; K <= n; ++K) replay(n, K);
for (let k = 4; k <= 300; ++k) {
  perturbation(k);
  ++perturbations;
}
console.log(JSON.stringify({pairs, perturbations, lifted, rejected, optimized}));
