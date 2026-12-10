# R3-05 — Actual signed compensation in the selected-prefix branch

**10 December 2026. Mathematical derivation plus four uncompiled Lean candidates.**

Baseline: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
No independent supplier is constructed. No original frozen unit is promoted.
`proof_acceptance=false`; `independent_supplier_admitted=false`.

## 1. New result and precise scope

Round 2 established that paying the uniform served-prime clearing price on a fixed positive fraction of rows is incompatible with the relaxed allowance, provided the other allocated costs are nonnegative. It expressly left a genuinely negative signed contribution outside that conclusion.

This addition bounds the actual negative completion term on the **selected-prefix / fixed-M49-completion branch**. It then derives a quantitative affordable-pivot bound from the **full signed aggregate**, without assuming that its non-index part is nonnegative. The estimate applies to one actual selected family and one fixed completion of that same family. It is not a statement about every possible `RelaxedAggregateReceipt`: that definition does not impose selected near-spanning and does not fix its prices to `m49Q` and `m49G`.

The charge hypothesis is exact: `r * E * log p ≤ J`, where `J` is the actual signed prefix charge appearing in the aggregate. A bound on the index parameter `δ` alone is not silently treated as a bound on `J`. The explicit standard and displayed sharp uniform-price constructions satisfy that identification as explained below. The result is not a lower bound for an optimal physical index and does not rule out cheaper depth-dependent matrices or stronger ordinary covolume gains.

## 2. Source-bound data

Let `D : Data P`, `w : M48SelectedPrefix D`, and

```
z : M49FixedCompletion D w.n w.y V δ.
```

All notation below refers to these literal objects:

- `ρ = D.rowDim`, `n = w.n`, `k = z.k`;
- `ℓ = D.logB`, `B = D.budget`, `b = D.b`, `L = ℓ B`;
- `H = D.mainHeight`;
- `C = m49Q D k + k * m49G D`;
- `T = (2ρ+n)L + C − kH`.

The inspected sources provide:

1. `z.dim_eq`: `ρ = n+k`;
2. `w.near`: `(1−4/b²)ρ ≤ n`;
3. source scale bounds `b ≥ 1000`, `ℓ ≥ 64`, `B > 0`, and `b ≤ ℓB`;
4. the retained `m49_raw_main_height_abs P D`: `|H| ≤ b³`;
5. the actual definitions of `m49Q` and `m49G`, which give `C ≥ 0`.

The last point is a fact about the fixed source prices, not an assumption that all signed aggregate terms are positive. Namely,

```
m49Q D k = k * (D.x^99 + D.x₁^2 * D.b^2)
m49G D   = (2 * D.m * D.m) * (2 * D.t * D.x^999).
```

The real scales `D.x` and `D.x₁` are positive exponentials and the remaining coefficients are nonnegative.

Source references at the assigned immutable head:

- [M48SelectedPrefix.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48SelectedPrefix.lean)
- [M49FixedCompletionData.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/M49FixedCompletionData.lean)
- [M49HeightScale.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean)
- [RebaseDefinitions.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/S34Slack/RebaseDefinitions.lean)

The arithmetic height source retains Alpöge / Claude / Anthropic attribution and the upstream pin `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. Its presence in the current source is not a fresh qualification receipt.

## 3. Independently bounded negative compensation

Near-spanning and the same-completion dimension equation imply

\[
kb^2\le4\rho.
\]

Since `b² ≥ 16`, this gives `k ≤ ρ/4` and `n ≥ 3ρ/4`. The actual height and scale estimates imply

\[
kH\le kb^3\le4\rho b\le4\rho L.
\]

Consequently,

\[
\boxed{T\ge-\frac73nL.}
\]

One exact positive-term certificate is

\[
T+\frac73nL
=C+(4\rho L-kH)+\frac83\left(n-\frac34\rho\right)L+\frac23nL.
\]

Every term on the right is nonnegative under the stated actual inputs. No sign hypothesis on `H`, `V`, or `δ` is added. The coefficient `7/3` is deliberately coarse and is not an optimum claim.

This is strictly more permissive than assuming `T ≥ 0`. Scalar diagnostic values `b=L=1000`, `ρ=1,000,000`, `n=999,996`, `k=4`, `H=b³`, `C=0` satisfy the stated scalar constraints and give a negative `T`, while the lower bound above holds. These are boundary controls, not an instantiation of all arithmetic `Data` fields.

## 4. Full signed allowance forces a vanishing uniform-price fraction

Now fix the actual served parameters `M=18480`, `d=9239`, `p=535919`, and write

\[
E=D.\mathrm{m48ProjectedClearance}(535919),\qquad
C_0=18480\cdot535919=9,903,783,120.
\]

Suppose `S ≥ 1`, the actual aggregate charge satisfies

\[
rE\log p\le J,
\]

and the full signed budget for this family and completion is

\[
T+J\le n\ell^2BS.
\]

The new compensation bound gives

\[
rE\log p\le n\ell^2BS+\frac73n\ell B\le2n\ell^2BS,
\]

because `ℓ ≥ 64` and `S ≥ 1`. Apply the already integrated Round 2 root `served_uniform_pivot_budget_bound` with scale multiplier `2S`. The result is

\[
\boxed{mr\le4C_0n\ell^5S.}
\]

Thus the full signed estimate, including the actual negative completion term, gives the same decisive exponent with a larger fixed constant.

At the original M50 first scale `ℓ=x^ε`, `m ≥ x^(1/2)`, `S=x^σ` and `σ ≥ 0`,

\[
\boxed{r\le39,615,132,480\,n\,x^{5\varepsilon+\sigma-1/2}.}
\]

The Round 2 root is reused; its proof is not counted as new work. Its source is [ActualClearanceObstruction.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/S34Slack/ActualClearanceObstruction.lean).

Under the original conditions

\[
0<\varepsilon<1/100,\quad \sigma\ge0,\quad
6\varepsilon+\sigma<\eta\le1/2,
\]

the exponent is strictly below `−ε`. Hence the affordable uniformly priced fraction tends to zero. If all rows are uniformly priced, take `r=n`; for `n>0` the inequality eventually contradicts a coefficient below one.

The eventual root quantifies over each admissible second-scale rebase, every selected prefix at that rebased datum, every fixed completion of that prefix, and every charge `J` satisfying the displayed uniform-price identification. The eventual threshold depends only on the fixed exponents and numerical constant. It is chosen before the rebased datum, second scale, row family, completion and charge. The rebase preserves `x` and `logB`; the argument recomputes `E` at the rebased datum rather than asserting that `E` is invariant.

## 5. The displayed sharp covolume gain is included, with explicit scope

The particular sharp selected family in `m48_selected_prefix_sharp` admits the exponent

\[
V=n(H-mr+L-2\log d).
\]

If its chosen index is the displayed uniform diagonal price, `δ ≥ nE log p`, the natural corresponding prefix charge is

\[
J=2\delta-2n\log d.
\]

One must justify `nE log p ≤ J` before using the four new roots. This follows for the served example from the existing source bound

\[
E>(\ell^{41}-1)B
\]

in `m48_served_clearance_lower`. Since `ℓ≥64`, `b≤ℓB`, `b≥1000`, and `B>0`,

\[
E>\ell^{40}B=\ell^{39}(\ell B)
\ge64^3\cdot1000=262,144,000>2\cdot9239>2\log9239.
\]

Here `(ℓ^41−1) ≥ ℓ^40` follows from `ℓ≥64`; no additional `B≥1` premise is needed. Also `log535919≥1`. Therefore `E log p ≥ 2log d` and

\[
J=2\delta-2n\log d\ge2nE\log p-2n\log d\ge nE\log p.
\]

This is a **paper corollary**, not a fifth compiled Lean theorem. It covers the explicit displayed sharp exponent and uniform diagonal price if the corresponding fixed completion is supplied. It does not assert a lower bound on every admissible covolume exponent `V`: additional norm savings or cheaper optimal index remain separate possibilities.

Source: [M48ServedClearance.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ServedClearance.lean).

## 6. Exact downstream consequence and remaining arithmetic

The target `S34S.08::relaxed-power` still requires an actual `RelaxedAtScale` supplier and its literal two-sided aggregate. The present result constrains the displayed selected-prefix construction: the actual `−kH` compensation and its displayed sharp ordinary gain do not repair uniform pricing at the served example. It supplies no index matrix, no depth distribution, no new compatible completion and no rich prime population.

The smallest remaining price task in this branch is a same-family, all-place bound for the actual tested determinant depth sums, with the original rational scale and level cost counted once. The existing physical transfer exposes sums of the form

\[
\sum_{j\in J_{p,\iota,\vartheta}}\min(v_j,E_p),
\]

where the tested depths are upper bounds for physical clearing, not asserted minima. A usable common prime price must dominate every permitted place and twist after the family and price are fixed. The resulting total charge must meet the literal signed budget on the same completion; selecting rows or scales separately for different terms remains invalid. A stronger ordinary covolume saving would instead need its own actual compatible proof.

## 7. Files, fixture order and observed verification

Four candidate roots in `SignedAggregateCompensation.lean` correspond to the four literal propositions in `SignedAggregateExpected.lean`:

1. `selected_signed_overhead_lower`;
2. `served_signed_pivot_budget_bound`;
3. `served_signed_pivot_density_at_scale`;
4. `eventual_no_selected_uniform_signed_aggregate`.

The fixture was authored before the candidate and frozen in commit `954309eafd1c04200611e0b2206d5d995b548640`. Its SHA-256 is `b2dcafc418e87521562f8f0fe06cd7c0d769ef8b67146d0f94abbc1a11d7f42a`. The executor subsequently restarted; the fixture and candidate were reconstructed from their exact previously recorded bytes. Both original hashes were reproduced. Parent coordination recovered the exact fixture commit object from its original tree and metadata, rather than inventing an ancestry.

The original candidate bytes have SHA-256 `8bffc41bbdfbe40ab3863b9dc36f6655de3106c805ee72424b2f110ce04c8bba` and are preserved as `SignedAggregateCompensation.pre_review.lean`. A subsequent source review added an explicit local proof `0 ≤ D.logB` before invoking `positivity`, without changing any proposition. The current candidate SHA-256 is `1072bed2d290a5770c82e7ef7c3d977babd76cfe2dc5370be8f5f13b0025ed94`.

`check_signed_aggregate_controls.py` executed in normal and optimized Python modes. Both runs passed 16 labelled finite diagnostics, including 216 exact rational boundary/certificate tuples, and produced byte-identical JSON. The script does not use Python `assert`, so its checks remain active under `-O`. It tests genuine negative overhead, zero-rank boundaries, the role of near-spanning/dimension/height/cost hypotheses, the charge-versus-index distinction, and exact exponent/constant arithmetic. After a second temporary outage, the sharp-gain majorant was explicitly updated to the bound `64^3*1000>2*9239` used above, without a `B≥1` premise; fresh executions are recorded in `signed_controls_receipt.json`.

These controls are **finite diagnostics only**. Counterexamples after deleting a hypothesis are not Lean kernel-negative controls. No arithmetic `Data` instance was manufactured. No Lean compilation, rigid type comparison, transitive axiom audit, four-channel closure, fresh kernel repetition, dependency rebuild, or alternate checker has been completed by this subtask. All four roots remain `CANDIDATE_UNCOMPILED` pending the parent verification attempt and exact qualification workflow.
