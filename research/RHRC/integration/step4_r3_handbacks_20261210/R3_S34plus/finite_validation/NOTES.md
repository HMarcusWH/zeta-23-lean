# R3 S34+ finite mathematical controls

## Scope and result

Both ordinary Python and `python -O` completed successfully and produced identical mathematical results. Each mode executed 447,924 explicit property checks across 163 small integer row pools. All checks use exceptions rather than Python `assert`, so optimization does not remove a gate. The logs are `normal.json` and `optimized.json`; `execution-receipt.json` records exact commands, counts and source identities.

These are finite controls for the proposed reductions, not general proofs, Lean qualifications, or actual arithmetic selected-family certificates. `proof_acceptance=false`, `actual_arithmetic_certificate=false`, and `independent_supplier_admitted=false` throughout.

## Independent finite oracles

Greedy selection uses exact rational Gaussian elimination. A separate integer-minor enumeration with a permutation determinant independently computes every tested subset rank. Exhaustive enumeration of all cardinality-n independent subsets supplies the minimum-cost oracle; it does not reuse greedy decisions.

There are 22,536 integer-weight target cases and 11,213 logarithmic-price target cases per mode. Logarithmic prices are encoded exactly by positive integers `2^e2 * 3^e3`: ordering these integers orders their logarithms, and multiplying them represents adding logarithmic costs. No floating point logarithm is used.

For each feasible target n, the checks cover:

1. Greedy returns n independent rows.
2. Its total cost equals the exhaustive minimum.
3. Every cost prefix contains exactly `min(n, rank(prefix))` chosen rows.
4. The rank-increment cost formula equals the exhaustive minimum.
5. The corresponding tail-rank formula agrees, using exact fractions for multiplicative ratios.

Targets above the total rank are independently rejected by the exhaustive oracle. Empty pools, zero target size, nonempty zero-rank pools, deficient rank and tied weights are included. Signed integer weights are also tested. One duplicate-tagged-vector pool exercises the broader indexed version; the remaining distinct-vector pools model finite sets of vectors.

## Two-tier controls

For every selected shallow subset F and feasible n, a shallow-first independent selection is compared with all independent n-subsets. Across 5,721 cardinality targets, it retains exactly `min(n, rank(F))` shallow rows, and no independent n-subset retains more. For n equal to total rank, the selected family spans the full pool.

Across 34,326 cost-bound cases, its cost is at most

`min(n, rank(F)) * tau + (n - min(n, rank(F))) * H`.

The tested cost hypotheses are exactly upper bounds on shallow rows and on all rows. They do not require positivity or `tau <= H`; negative bounds and `tau > H` are included. When the literal costs are tau on F and H outside F with `tau <= H`, exhaustive enumeration confirms sharpness of the bound.

## Why per-prime selections cannot be combined

Take rows e1=(1,0) and e2=(0,1), and choose one row. Give them 2-adic depths `(0,5)` and 3-adic depths `(5,0)`. Each prime separately has minimum depth zero, using a different row. No single row attains both minima. The independently minimized product is 1, but the actual common-row minimum is `min(3^5,2^5)=32`. Four positive depth choices were checked. This is a generic finite counterexample, not a counterexample in the arithmetic carrier.

## Unchanged R2 arithmetic diagnostic

The exact baseline `finite_controls.js` was replayed without modification and its bytes matched commit `9f62bf89b4e86adcdfea155c2322859bed000bdd`. Its original 59 checks passed: 48 positive scalar cases, five explicit negative cases and six arithmetic-fixture checks. These include primality of d=9239 and p=535919, `p+1=29*18480`, the quadratic nonsplit residue, the collision-constant margin and the exact `64^39=2^234` gap factor. The preserved source is `baseline_finite_controls.js`; its complete raw result is `baseline-finite-controls.json`.

The scalar diagnostic concerns the uniform full-row clearing construction. It supplies no lower bound on optimal matrix index, no arithmetic depth distribution estimate and no general feasibility estimate from this one pair of primes.

## Paper-level consistency review of the proposed sources

The two-tier basis argument is mathematically sound: choose a basis A from F, extend A within E to a basis B of span(E), then B intersect F is independent and contains A. Consequently it spans F and has size rank(F). The cost proof partitions B into `B intersect F` and `B minus F` and applies the two literal upper bounds. It requires no sign or ordering premise on those bounds.

The weighted rank-profile statement follows by sorting one common finite pool by its global cost and greedily extending an independent family to n rows. Every completed cost prefix saturates its available rank up to n. Telescoping the resulting rank increments yields both tested formulas. The resulting minimum is over the specified rowwise certificate model; arbitrary clearing matrices may achieve a lower index, so the profile is not an optimum matrix-index lower bound.

The actual tested-depth candidate inspected here retains one selected witness and tests each row's exponent before all allowed places and twists. Its diagonal determinant uses the sum of tested row exponents. The level term is charged once and non-level prices sum over the exceptional set with the level prime erased. The literal cap remains an explicit premise in the exact-short receiver. No quantified shallow-rank estimate is established by these finite controls or by this paper-level inspection. Lean elaboration and all qualification phases remain separate.
