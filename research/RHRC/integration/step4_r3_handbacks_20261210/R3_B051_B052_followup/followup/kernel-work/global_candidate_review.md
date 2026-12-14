# Independent review of the selected marked quotient candidate

**Disposition:** source and paper review found no mathematical error or definite API mismatch. No compilation, source edit, or commit was performed. Both roots remain candidates until exact-source qualification.

## Reviewed identities

- Candidate: `repo/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48SelectedMarkedQuotient.lean`.
- Candidate SHA-256: `4923aab1ad6fa852a345c588ae9dabd5edfd7eaaf67081654950d0bb9f9783eb`.
- Frozen expectation: `verification/step4-pr333/r3-b051-b052-followup-20261210/expected/SelectedMarkedQuotientExpected.lean`.
- Expectation SHA-256: `6720d2d918fb2c05ce92dfd8d28c28570aeee98a9dc93122c47c82c4aca278bf`.
- A whitespace-normalized source-signature comparison passed for both `selectedMarkedQuotientIndex` and `servedMarkedCostRatio`. This is not a Lean type comparison or kernel receipt.

## Global selected index

The candidate retains the same `w : M48SelectedPrefix D`, hence the same q, finite translate set and physical rows. It chooses the real prime charge before the local place and multifold twist:

\[
e(p)=\begin{cases}
0,&\texttt{isUnmarkedScalePrime}(p),\\
|w.t|\dim_{\mathbb C}\mathrm{Column}\,
\operatorname{allowedLoss}(p)\log p,&\text{otherwise}.
\end{cases}
\]

The filtered finite sum is bounded by the actual `sum_allowedLoss_mul_log_le`. That retained theorem already includes `3 loss(p)` at nonsplit p and the level term at N. No second factor 3 and no second level charge appear. Multiplication by `|w.t| dimColumn` is by a nonnegative real number. The separate cap proof multiplies the original `w.count` by the positive arithmetic budget. It does not divide by rowDim or introduce a row-positivity premise.

### Actual local API cases

| Branch | Checked source and conclusion |
| --- | --- |
| `isUnmarkedScalePrime p` | `w.scale p` simplifies to the unmarked exponent. `zero_index_of_unmarked_scale` applies to the actual small-nonsplit receipt and the same `w.member`, returning determinant 1 and theta-integral recombinations. |
| `p = N` outside that class | The branch substitutes p and calls `m48_level_projected_index` with the original hybrid scale and rows. Its bound is exactly the selected prime charge. The retained level lemma uses the direct Fourier-index/gauge branch through the generic private receiver; it does not call the closing Bμ index theorem in its body. |
| Nonsplit p outside the unmarked class | If p were unserved, `isUnmarkedScalePrime_of_not_served hp` would contradict the branch assumption. The resulting served receipt and the actual `p < x₁` fact satisfy `exists_isMarked`. The hybrid exponent then equals the retained exponent, so `m48_marked_physical_family_matrix` applies directly. |
| Outside nonsplit and away from N | The scale exponent simplifies to zero. The actual ramified-prime membership theorem rules out p=d. `projected_integral_of_unit_scale` and `unit_index_of_integral_family` therefore return the required determinant-1 matrix on the same rows. |

The local marked root chooses its ℓ before the finite family and its matrix before all permitted twists at the chosen place. The global candidate instantiates that stronger result at the caller twist; it does not reverse the quantifier order. The real bound uses `allowedLoss(p) dimColumn`, so neither the place-dependent full mark nor ℓ enters the pre-place charge.

For `det A ∣ p^(ℓ|t|)`, the actual valuation-ring `le_of_dvd` gives the lower norm bound in the correct direction. The subsequent logarithm calculation is the same pattern as the existing `m48_projected_index_of_column_bound` receiver. Its natural-power form `p^(ℓ|t|)` is equivalent to that receiver's `(p^ℓ)^|t|`. Multiplying `ℓ ≤ allowedLoss(p) dimColumn` by `|t| log p ≥ 0` yields exactly the desired exponential price. No DVR or p-uniformizer assumption is used.

`w.member` uses the abbreviation `m48ScaledMap`, whose expansion is the local theorem's literal scaled projected map; no unrelated row family is substituted. Empty or dependent families do not create an extra condition in `IndexLe` or the local matrix API.

## Served charge identity

`m48_served_example D` has type

\[
535919\in\mathrm{nonsplitPrimes}\ \land\ \mathrm{IsServed}(535919).
\]

The actual definition of `IsServed` is `chiK = -1 ∧ ¬IsShortPrime ∧ Odd o₀ ∧ o₀ ≤ ceilLogM`. Thus the extraction `(m48_served_example D).2.2.1` is correctly the no-short-prime condition.

Unfolding the actual `allowedLoss`, `loss` and `budget` definitions gives

\[
3\frac{faL^2}{535919}\log(535919)
=\frac{3\log(535919)}{535919L}\,faL^3.
\]

The candidate explicitly obtains `L ≠ 0` from `Data.HasLogBound.pos D`; the remaining proof is a field identity. The statement has no required `Fact (Prime 535919)` binder: `m48_served_example` already internalizes the prime proof, and the displayed price definitions themselves do not require a prime typeclass. No missing factor m is present, because the served condition excludes the short-prime multiplier.

This root proves only a certificate-price identity. The separately recorded `1.154×10⁻⁶` numerical estimate uses `L ≥ 64` and a rational exponential check; it is not part of this Lean statement and must not be reported as a computed physical layer profile.

## Existing broad conclusion and dependency classification

The broad selected-index conclusion already follows from the existing

```lean
D.hybrid_short_index w.scale w.t w.y w.member
```

and the same multiplication of `w.count` by the budget. The new global theorem therefore must be credited as a **retained-input dependency cut exposing the marked quotient route**, not a new independent affordability theorem. Its module header states this accurately.

The reviewed new proof bodies do not call `hybrid_short_index`, `exists_m48_hybrid_normalization`, `Data.short_forms`, a terminal, or `exists_indexDvd_Bmu_divisible`. They intentionally retain the B051/B052 product-type theorem, actual marked physical-integrality bridge, level Fourier arithmetic and zero-cost branches. The import cone still contains broader retained modules, so only a real declaration-level closure audit can certify the intended cut.

The actual strengthening supplied by the local interface is the exposed physical quotient `IndexDvd` and a finite-family matrix simultaneously valid for all allowed twists at each place. The global conclusion preserves the original selected cap and witnesses. It does not establish an independent twisted-Hecke supplier, identify an optimal determinant, prove a low-depth rank profile, or qualify peer candidates.

## Required fixes and remaining gate

No body-only fix is justified by this source/paper review. Exact Lean elaboration must still check tactic execution, implicit instances and the final declarations against their frozen types. This review is not a proof receipt or dependency-qualification pass.

The physical-filtration agent independently reviewed the local `M48MarkedQuotientIndex` argument and likewise found no mathematical obstruction: full-sum comap avoids a ramified retraction, the common all-twist target is legitimate, and actual coordinate transport introduces no extra determinant charge. That review also supplies no compilation receipt.

Retained arithmetic attribution remains Alpöge / Claude / Anthropic, upstream `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.

## Inspected formatting-only follow-up

After the preceding review, root placed the final tactic sequence on one line:

```lean
field_simp [hL] <;> ring
```

The previously reviewed text had a newline before `<;> ring`. I inspected the current source and its hash. This is the same tactic composition, with no change to the statement, arithmetic argument or dependency classification. Current candidate SHA-256: `4a13f594b2709080feb238cabeeea02b47434cb27b045d5654f5fe5f2aa42090`. No compilation or candidate edit was performed during this follow-up review.
