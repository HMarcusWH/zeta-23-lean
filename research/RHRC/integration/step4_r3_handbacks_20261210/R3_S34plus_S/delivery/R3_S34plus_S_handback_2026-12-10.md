# R3-05 · S34+.S — actual mesh and signed-compensation reductions

**Research handback — 10 December 2026**  
**Disposition: two new quantitative source-specific reductions; both independent suppliers remain OPEN.**  
**Lean: ten new candidate roots, zero candidate roots compiled or admitted.**  
**RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN.**

## 1. Outcome and source identity

This handback completes the assignment's meaningful-partial-result branch. It does not construct either S34S.08 supplier. It supplies actual isolated Lean source, independent literal expectations with explicit correction history, complete mathematical derivations, proposed exact-comparison sources, finite diagnostics, and evidence of the current verification blockers.

The first result uses positivity in the actual prime-error finite sum to reduce a complete real window to fewer than Y^(1−s)+2 explicit clipped-grid samples. The second independently bounds the actual negative height contribution on the selected-prefix/fixed-completion branch, extending the R2 uniform-pricing obstruction to its full signed budget. Neither result is a duplicate of the eighteen R2 roots.

| Identity | Value |
|---|---|
| Repository | HMarcusWH/zeta-23-lean |
| Assigned immutable base | `9f62bf89b4e86adcdfea155c2322859bed000bdd` |
| Base tree | `5065d9c3573765299fa37fc03ae72edc8f6b9a4d` |
| Isolated local branch | `research/step4-r3-s34slack-20261210` |
| Final local head | `a000f1c1bb401191f9cbc6fa5ba663da17d321f8` |
| Final tree | `f6369cf4dc1007f4ce176d494dc887fead109bf2` |
| Source delta | 15 new paths; zero existing paths modified or deleted |
| Live PR head observed | `832323de1f765f7a8f703ef5ff3e74a9a7a162e9` |
| Main observed | `f6471f0e2027e2aaaca1315e0768826ee01e5840` |
| Publication | Portable patch and Git bundle; local branch was not pushed |
| Admission | `proof_acceptance=false`; `independent_supplier_admitted=false` |

The patch is a full-index Git diff from the assigned base to the local head. Clean-index application against the base reproduces the final tree exactly. It also applies to the observed newer PR head and preserves all eight concurrent postimages. The newer changes concern S3 SourceMatch and its source/verification bindings, not this lane. These are source-compatibility results, not proof qualification on either head. PR333 remains open, draft and unmerged. This task made no write to PR333/main and dispatched no CI.

The evidence includes a verified portable bundle of the local history, requiring the stated base. Reproduce the comparison with `git diff 9f62bf89b4e86adcdfea155c2322859bed000bdd a000f1c1bb401191f9cbc6fa5ba663da17d321f8` after fetching the bundle. No GitHub URL is claimed for the unpublished local head.

## 2. New arithmetic reduction: a finite grid covers the full window

### Exact transport from the actual source

Let d be a prime, M a nonzero natural modulus, R(x)=primeError(d,M,x), and φ=φ(M)>0. For 0<x≤z, take the same integer A=⌈z⌉ in both applications of the actual `primeError_eq_sum` identity:

\[
R(v)=\sum_{\nu=1}^{A}\lambda_{d,M}(\nu)
\frac{(A/\nu-A/v)_+}{A}
-\frac{\log v}{\varphi(M)}-\Re\operatorname{logDerivMean}(d,M,1).
\]

The existing `lambdaClass_nonneg_and_abs_le` theorem supplies nonnegative arithmetic weights. Since A/z≤A/x, each ramp summand at x is no larger than the corresponding summand at z. The centering constant cancels. Therefore

\[
\boxed{R(x)\le R(z)+\frac{\log z-\log x}{\varphi(M)}.}
\]

This derivation uses the actual arithmetic identity; it assumes no tail, selector, population supplier, RH or GRH. Its retained source is [PrimeError.lean at the assigned base](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/New/Endgame/PrimeError.lean), adapted from Alpöge / Claude / Anthropic, lsernau/grh-lean `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.

For s≤1/2, C≥0, a right sample satisfying z−x≤D x^(1/2+s) and R(z)≤C z^(−1/2+s) then gives

\[
\boxed{R(x)\le\left(C+\frac{D}{\varphi(M)}\right)x^{-1/2+s}.}
\]

Indeed, log(z/x)≤(z−x)/x and z^(−1/2+s)≤x^(−1/2+s). A separate D≥0 premise is unnecessary: the nonnegative gap and the displayed inequality already force it. The window application uses D=1.

### Clipping preserves both original endpoints

For 0<s≤1/2 and Y≥2, define

\[
T=Y^{3/2},\quad h=Y^{1/2+s},\quad
K=\left\lceil\frac{T-Y}{h}\right\rceil,\quad
z_j=\min(Y+jh,T)\qquad(0\le j\le K).
\]

Every sample remains inside the original closed window. For any x∈[Y,T], choose j=⌈(x−Y)/h⌉. Then j≤K, x≤z_j≤T, and z_j−x<h≤x^(1/2+s). The left endpoint uses j=0; the right endpoint is the clipped final sample. Consequently all finite sample inequalities

\[
R(z_j)\le C z_j^{-1/2+s}\quad(0\le j\le K)
\]

imply

\[
\boxed{R(x)\le\left(C+\frac1{3840}\right)x^{-1/2+s}
\quad\text{for every }x\in[Y,Y^{3/2}]}
\]

at M=18480, whose totient is 3840. The same prime, same complete window, and fixed amplitude are retained. The converse follows by restricting a complete-window bound to its grid. This proves a paper-level equivalence between the actual `PointwiseWindowGood s d` predicate and its explicitly expanded cofinal finite-grid version; its Lean implementation remains uncompiled.

The number of sample indices satisfies

\[
K+1<Y^{1-s}-Y^{1/2-s}+2<Y^{1-s}+2.
\]

The separate support candidate proves the final bound for every real s and Y≥1. It counts indices; any repeated samples could only reduce the distinct point count. This is a quantitative reduction in the interpolation task, not a proof of any sample value or population.

### The exact balanced target still needs its analytic input

The existing [FixedPrimeBalancedSelector.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/FixedPrimeBalancedSelector.lean) already contains the pointwise/balanced equivalence. Repeating it would not be a new result. The new grid equivalence composes with that receiver while retaining its literal `EighthPowerTail (primeError d 18480)` premise. The zero-coefficient direction chooses A_x=0 before all second-scale u. The equivalence's reverse direction retains the original M51 signed selector.

Under that explicitly quantified per-prime tail family, S34S.08::balanced-windows is equivalent to CountRich of the cofinal grid-good primes for every 0<s<3/8, using the existing R2 tolerance extension. The tail and the rich grid population are both still unsupplied. The existing conditional contour route's `FixedPowerTail (5/48)` is weaker than an eighth-power tail and is not silently substituted. A different sufficient tail would require its own verified adapter. The unchanged t(x)=10^6 log x, same-prime R_M/R_1, fixed C_d, complete windows and ∃A_x∀u order remain intact.

## 3. New signed aggregate restriction: actual negative compensation cannot rescue uniform pricing

### Same family, same fixed completion

Take an actual w:M48SelectedPrefix D and z:M49FixedCompletion D w.n w.y V δ. Write ρ=rowDim, n=w.n, k=z.k, ℓ=logB, B=budget, L=ℓB, H=mainHeight, and

\[
T=(2\rho+n)L+Q+kg-kH,
\quad Q=\mathrm{m49Q}(D,k),\quad g=\mathrm{m49G}(D).
\]

The retained source provides n+k=ρ, (1−4/b²)ρ≤n, |H|≤b³, b≥1000, ℓ≥64, B>0 and b≤L. The actual fixed Q and g are nonnegative. From these same-data statements,

\[
kb^2\le4\rho,\quad n\ge\tfrac34\rho,
\quad kH\le kb^3\le4\rho b\le4\rho L.
\]

Thus the full non-index overhead, which may genuinely be negative, obeys

\[
\boxed{T\ge-\tfrac73nL.}
\]

A positive-term certificate is

\[
T+\tfrac73nL=(Q+kg)+(4\rho L-kH)
+\tfrac83(n-\tfrac34\rho)L+\tfrac23nL\ge0.
\]

Independent review found the stronger scalar −5nL/3 bound also follows; the delivered −7nL/3 is conservative and sufficient. No sign premise on H,V or δ is added, and zero ranks are included. The raw-height dependency remains attributed and unqualified here; see [M49HeightScale.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/M49HeightScale.lean).

### Quantitative restriction under the literal signed budget

Use the actual served parameters M=18480,d=9239,p=535919. Put E=D.m48ProjectedClearance(p) and C₀=18480·535919=9,903,783,120. If S≥1, the actual charge identifies uniform payment for r pivots,

\[
rE\log p\le J,
\]

and the same completion satisfies its full signed budget T+J≤nℓ²BS, then

\[
rE\log p\le n\ell^2BS+\tfrac73n\ell B\le2n\ell^2BS.
\]

Applying the already integrated R2 actual pivot bound at 2S gives mr≤4C₀nℓ⁵S. At the actual M50 scale ℓ=x^ε, m≥x^(1/2), S=x^σ and σ≥0,

\[
\boxed{r\le39{,}615{,}132{,}480\,n\,
 x^{5\varepsilon+\sigma-1/2}.}
\]

For 0<ε<1/100 and 6ε+σ<η≤1/2, this exponent is strictly below −ε. The affordable uniformly priced fraction therefore tends to zero even with actual negative height compensation. Taking r=n>0 eventually contradicts full-row uniform pricing. The threshold is chosen before the datum, admissible rebase, selected prefix, fixed completion and J. Rebase preserves x and ℓ; the clearing exponent is recomputed on the rebased datum, not assumed invariant.

### J is not automatically δ

The extra hypothesis is on the aggregate charge J. An arbitrary IndexLe receipt or fixed completion does not imply it. The ordinary displayed construction J=2δ satisfies it when δ pays the specified nonnegative uniform price. The explicit sharp covolume construction can choose J=2δ−2n log d, and must be checked separately.

The included paper-only corollary does that for the displayed sharp family and uniform diagonal price. The source `m48_served_clearance_lower` gives E>(ℓ^41−1)B. Since ℓ≥64 and ℓB≥b≥1000,

\[
E>\ell^{40}B=\ell^{39}(\ell B)
\ge64^3\cdot1000>2\cdot9239>2\log9239.
\]

Together with log535919≥1, this ensures J≥nE log p when δ≥nE log p. No extra B≥1 assumption is needed. This is a paper corollary, not an additional Lean root or checked claim.

The obstruction concerns the selected-prefix/fixed-M49-completion branch with the displayed charge identification. It does not bound the optimal physical index, exclude cheaper tested-depth constructions, establish arbitrary ordinary-covolume lower bounds, or rule out every RelaxedAggregateReceipt. It does not construct nmr≤J* or any two-sided receipt.

## 4. New roots and literal expectations

All ten rows remain CANDIDATE_UNCOMPILED. The exact expanded expected proposition, binder forms, source/blob/SHA-256 identities and phase outcomes are in the manifest and proposed supplemental map. The original registry is unchanged.

| ID | New root suffix | Independent literal expectation |
|---|---|---|
| R3-05.01 | `selected_signed_overhead_lower` | `R3S34SlackSignedAggregateExpected.SelectedSignedOverhead` |
| R3-05.02 | `served_signed_pivot_budget_bound` | `R3S34SlackSignedAggregateExpected.ServedSignedPivotBound` |
| R3-05.03 | `served_signed_pivot_density_at_scale` | `R3S34SlackSignedAggregateExpected.ServedSignedPivotDensity` |
| R3-05.04 | `eventual_no_selected_uniform_signed_aggregate` | `R3S34SlackSignedAggregateExpected.EventualNoSelectedUniformSignedAggregate` |
| R3-05.05 | `primeError_right_transport` | `S34SlackR3MeshExpected.RightTransport` |
| R3-05.06 | `primeError_power_mesh_bound` | `S34SlackR3MeshExpected.PowerMesh` |
| R3-05.07 | `pointwise_window_good_iff_clipped_grid` | `S34SlackR3MeshExpected.WindowGridEquivalence` |
| R3-05.08 | `balanced_good_iff_clipped_grid` | `S34SlackR3MeshExpected.BalancedGridEquivalence` |
| R3-05.09 | `balanced_supplier_iff_small_clipped_grid` | `S34SlackR3MeshExpected.SmallGridSupplier` |
| R3-05.10 | `clipped_grid_index_count_lt` | `S34SlackR3MeshExpected.ClippedGridSize` |

All roots are in `Zeta23Arithmetic.Research.Step4Compression.S34Slack`. The three proposed comparison modules reuse the existing rigid comparator source; they do not form a replacement qualifier. A source-name check confirmed the ten actual declarations and ten expectation declarations. No exact Lean type comparison has run.

The signed and initial grid fixtures preceded candidate drafting. The original exact fixture commits were recovered after a temporary-storage reset, with matching Git object hashes. Independent review then found three `→`/`↔` precedence errors in the new grid fixture. Their correction is explicitly retrospective after source drafting, before any compilation. Both versions and parser-source evidence are retained. No original frozen fixture was modified. Candidate theorem headers use explicit hypotheses and had no corresponding precedence defect. A later source-only consumer naming typo was corrected before the final source commit; it produced no compiler receipt.

## 5. Original sixteen units and both selector alternatives

| Original unit | R3 disposition |
|---|---|
| S34S.01 | Existing support body unchanged; current proof replay unqualified |
| S34S.02 | Existing conditional receiver unchanged; unqualified |
| S34S.03 | Existing support body unchanged; unqualified |
| S34S.04 | Manual literal source match; all three Lean definitional comparisons uncompiled |
| S34S.05 | Existing conditional receiver unchanged; unqualified |
| S34S.06 | Existing complete-window receiver unchanged; unqualified |
| S34S.07::gamma | Conditional Gamma receiver unchanged; no accepted selector |
| S34S.07::retained-window | Conditional retained receiver unchanged; no accepted selector |
| S34S.08::relaxed-power | OPEN_MATHEMATICS; no independent supplier |
| S34S.08::balanced-windows | OPEN_MATHEMATICS; no independent supplier |
| S34S.09::balanced-gamma | BLOCKED_INDEPENDENT_SUPPLIER |
| S34S.09::balanced-retained | BLOCKED_INDEPENDENT_SUPPLIER |
| S34S.09::power-gamma | BLOCKED_INDEPENDENT_SUPPLIER |
| S34S.09::power-retained | BLOCKED_INDEPENDENT_SUPPLIER |
| I333.S34SLACK.POWER.C::gamma | Conditional Gamma receiver unchanged; unqualified |
| I333.S34SLACK.POWER.C::retained-window | Conditional retained receiver unchanged; unqualified |

The machine ledger preserves all original row fields and effective mappings. S34S.04 retains the exact balanced definition rather than treating it as a missing theorem. `balanced-selector` and `power-selector` both retain separate Gamma and retained-window variants; both accepted-selector fields remain null. The four apparent closed terminal bodies still use the existing hybrid supplier chain and are not independently supplied endpoints. Source-level call observations are not full dependency-cut receipts.

## 6. Eighteen existing R2 comparison dispositions

Every row below had its candidate/fixture source bytes authenticated by the existing narrow generator. Every row still has **CANDIDATE_UNCOMPILED / BLOCKED_ENVIRONMENT**, with exact type, binders, axioms, closure, object repetition, independent dependencies and alternate checking unrun. Donor reports are preserved separately.

| Root ID | Root suffix |
|---|---|
| R2-05.01 | `eventual_no_nonnegative_uniform_price_allocation` |
| R2-05.02 | `eventual_rebased_uniform_logprice_over_power_allowance` |
| R2-05.03 | `eventual_served_clearance_over_power_allowance` |
| R2-05.04 | `served_clearance_over_power_allowance` |
| R2-05.05 | `served_clearance_scale_absorption` |
| R2-05.06 | `served_clearance_scaled_lower` |
| R2-05.07 | `served_uniform_pivot_budget_bound` |
| R2-05.08 | `served_uniform_pivot_density_at_scale` |
| R2-05.09 | `balancedGood_mono_tolerance` |
| R2-05.10 | `balanced_residual_mono_tolerance` |
| R2-05.11 | `balanced_supplier_iff_small_tolerance` |
| R2-05.12 | `countRich_balancedGood_mono_tolerance` |
| R2-05.13 | `boundary_complete_windows` |
| R2-05.14 | `cofinal_balanced_zeros` |
| R2-05.15 | `complete_window_failure` |
| R2-05.16 | `eighth_power_tail` |
| R2-05.17 | `eventual_complete_window_failure` |
| R2-05.18 | `signed_selector` |

## 7. What actually ran, and what did not

| Phase | Retained observation |
|---|---|
| Source delta and patch replay | 15 additions only; clean-index replay PASS on assigned and newer heads; eight concurrent postimages unchanged |
| Git history bundle | Created and verified; requires the assigned base |
| Existing narrow probe generator | 18 comparisons across three scopes, in normal and optimized Python; all twelve generated Lean files byte-identical |
| Existing probe-source controls | 13/13 pass in each Python mode |
| Existing exact algebra controls | 14/14 pass in each Python mode; outputs identical |
| New signed diagnostics | 16/16 pass in each mode, including 216 rational tuples; outputs identical |
| New grid diagnostics | 60/60 pass in each mode across eight exact rational cases; outputs identical |
| Manual review | One new-fixture precedence defect corrected; no further concrete mathematical defect found in the ten snapshotted roots |
| Pinned compiler | Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc; executable digest recorded |
| Actual project dependency preflight | Exit 1: missing pinned Mathlib.olean, before candidate elaboration |
| Independent grid-count fixture | Separate exit 1: missing Mathlib.Analysis.SpecialFunctions.Pow.Real.olean; no object produced |
| Positive comparator before restart | 30-second timeout, empty log; no qualification or source rejection |
| Intended negative kernel controls | No completed intended rejection; remaining controls stopped after prerequisite failure |
| Candidate Lean proof checks | Zero new or R2 candidate roots compiled |
| Complete four-channel closure and actual axiom audit | NOT RUN |
| Fresh identical-path object repeat | NOT RUN; source/finite-output comparison is separate |
| Independent dependency reconstruction / alternate checker | NOT PERFORMED / NOT RUN |
| Scientific admission | False; no original unit promoted |

The exact project diagnostic is retained in `qualification/common_definitions_preflight.log`:

```text
.../Zeta23/Step4Compression/Common/Definitions.lean:1:0: error:
object file '.../mathlib/.lake/build/lib/lean/Mathlib.olean'
of module Mathlib does not exist
```

The log SHA-256 is `fae0b0edf13f2f99c5783a19371df0934b33250c7e4e294315c42e78396abd4f`. The grid-count fixture log is separately retained, SHA-256 `a24e6c1f8ef4a47e0337be151fb75fb7ea42f2d8b9f49dbe314fc86cb8d36ac5`. These missing objects are environmental blockers, not mathematical rejections.

The inspected Mathlib source is the required `56a005855ea17e0b0958f73ec801ae140b0a1679`; cached package objects were neither independently rebuilt nor fully authenticated in this task. The unchanged formal `qualify.py stock` gate was not bypassed. All new bodies remain subject to the complete required qualification sequence.

The first executor restart erased temporary files. Valuable sources, fixture commits and evidence were reconstructed or reexecuted into the persistent workspace. The exact original fixture commits were recovered against their prior hashes. Fresh retained control/preflight runs are labelled reexecutions, not recovered original logs. The original comparator timeout's raw files remain missing and are reported only as prior tool-observed outcomes. A second outage delayed packaging; persisted candidate source checksums matched after recovery. No claims are based on lost artifacts.

The live assigned-head R2 composition job remained queued. The observed newer head had 36 returned workflows: 28 queued, six pending and two skipped; its R2 composition workflow was queued. No fresh hosted Lean proof receipt was available. These snapshots are dated run metadata, not proof acceptance.

## 8. Exact remaining mathematical obligations and peer handoff

**R3-02/03/04 — actual price on one compatible family.** Bound the tested determinant depth sums uniformly over places and permitted twists for the same selected q and y. Choose each prime price before place/twist variation, include the level charge exactly once, and fit their total into the literal full signed aggregate. The physical-transfer exponents remain tested upper bounds, not asserted minima. The new signed result rules out relying on the displayed uniform row price plus its bounded negative completion term in the served example. It supplies no affordable depth profile.

**R3-06/07 — population.** It now suffices for the one-sided complete-window predicate to prove all explicit clipped-grid sample inequalities, with one C_d>0 fixed before all horizons and a rich population of fixed allowed primes, for every 0<s<3/8. A single good sample, finitely many windows, or moving primes/amplitudes does not suffice. The interpolation increment is fixed at 1/3840.

**R3-08 — analytic receiver.** The delivered balanced/grid equivalence retains the explicit eighth-power tail family and the retained M51 dependency. Qualify or genuinely replace those exact premises through a separately proved adapter; the weaker conditional 5/48 power tail is not the supplied premise. Gamma and retained selector groups remain separate.

**Central — smallest next formal action.** Restore the exact pinned dependency objects in the authenticated compact stage and rerun the recorded unchanged Common.Definitions preflight plus the independent grid-count fixture. Then stage the three new literal aliases before their candidate modules and use the proposed ten-root map with the existing comparator and required gates. Continue the eighteen existing R2 comparisons and the original three S34S.04 equalities. Do not infer independence from imports or successful finite controls.

The delivered new source contains no placeholder or new axiom declarations on lexical inspection. That is not a full transitive allowed-axiom or forbidden-origin audit. The allowed axioms remain propext, Classical.choice and Quot.sound; retained arithmetic and M51 inputs remain explicitly attributed.

## 9. Package and delivery

The companion patch contains all fifteen added paths. The manifest includes pre/post Git blobs, SHA-256, sizes, all ten literal statements, exact phase outcomes, original-unit and R2-root ledgers, fixture ancestry and correction status, runtime/dependency identities, retained and missing evidence, and smallest next actions.

The evidence ZIP includes the patch, all added source/fixture/comparison/derivation/control files, the verified Git bundle, the original inputs, baseline/current metadata, complete retained verification logs, generated R2 probes, proposed new comparisons, manual review and parser excerpts, preserved pre-correction sources, command receipts and member hashes. There are no candidate proof objects or closure graphs because none were produced. `archive_contents.json` hashes every other payload member; the ZIP CRC/member hashes are verified after creation. Outer artifact digests belong to the separate delivery receipt, avoiding circular hashes.

The four requested files are the handback, patch, manifest and evidence ZIP. The delivery receipt records the actual upload destinations and readback checks. No external message to another person was sent.
