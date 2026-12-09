# S4 / M48 quotient-support review handoff

Date: 9 December 2026  
Base: `35de178dbbca5700ec884f368ec7849075a296fe`  
Base tree: `d5de256b4896caeb40e51479943992fd6701e4c7`  
Isolated review branch: `research/s4-m48-quotient-support-20261209-8d91`

## 1. Result and evidence boundary

This change supplies four M48 interface repairs, a direct same-witness full-Gram construction for S4.04, and nine generic quotient/determinant-price support declarations. It does **not** supply an independent universal M48 normalization or the independent S4.05/.06 suppliers.

The decisive missing arithmetic is an affordable local recombination matrix for the actual projected rows at the served primes, compatible with the one rational scale and ordinary-place bounds. The generic support explains how to preserve a good local determinant price once such a matrix is supplied; it does not prove that the arithmetic matrix has an affordable price.

All nine new generic theorem bodies compiled in the recorded working-source diagnostic. The full consumer/axiom/fresh qualification did not complete; the arithmetic changes remain uncompiled in this handoff. [The final stock diagnostic scope summary](receipts/final-stock-diagnostic/scope-summary.json) records the exact source blobs and object hashes. The narrow workflow is [.github/workflows/s4-m48-generic-support.yml](../../.github/workflows/s4-m48-generic-support.yml), driven by [qualify.py](qualify.py). Read its observed result from `generic-support-receipt.json` and the per-command logs uploaded from `RUNNER_TEMP/s4-generic-receipts`, together with the recorded source revision. An unrun or unsuccessful stage is not a pass. Even a successful generic stage qualifies only its stated generic scope; it cannot qualify the M48 arithmetic repairs, S4.04, a supplier, or a terminal.

The statuses `RH_OPEN`, `C1_OPEN`, and `STEP4_INDEPENDENT_SUPPLIER_OPEN` remain unchanged. No claim files, seals, frozen mathematical contracts, original expected fixtures, or existing source policies are changed.

## 2. Source repairs

All four M48 files are under `Zeta23Arithmetic/Research/Step4Compression/Continuation/`.

| File | Exact repair | Baseline blob | Prepared blob |
|---|---|---|---|
| M48UnmarkedScale.lean | Four projected-row/identity-family declarations now quantify over `D.MFoldTwist`. Only the column gauge and seesaw inputs use `ϑ.toTwist`, including explicit `G`, `Ψ`, `Bμ`, and `S ϑ.toTwist φ`. | `abd20189002c3b559241f2182ebe95c88bd6781a` | `0740d897942dc1daa08622b2e962ef979947cfba` |
| M48HybridNormalization.lean | The private projected-index transport and public level-prime index declaration take `D.MFoldTwist`; their underlying column inputs use `toTwist`. The retained `exists_indexDvd_Bmu_divisible` invocation is unchanged. | `0ba04d32c91e4785f9b25f5ce455e33bab99c4d2` | `8411be2f325e4d66eb58cca85a29821786c5639c` |
| M48ServedClearance.lean | Seven row/span/family and rank/pivot-index declarations take `D.MFoldTwist`. Their proof bodies and determinant prices are unchanged. | `26f37d19ab4c1883520cc4915aa3e34b810c4321` | `0ca8beca8906c59119a71a272ab2214388ab6e9b` |
| M48SelectedPrefix.lean | `M48ExceptionalMatricesOn` spells out its already inferred `(ϑ : D.MFoldTwist)` binder. | `e64ec4db83e1f8083287da0960b3ba881267d1fe` | `6d591cd3a37e0e7090622fc725b97ff0cf18b88a` |

The four UnmarkedScale names are `projected_integral_of_unmarked_scale`, `unit_index_of_integral_family`, `zero_index_of_unmarked_scale`, and `projected_integral_of_unit_scale`. The two HybridNormalization names are `m48_projected_index_of_column_bound` and `m48_level_projected_index`. The seven ServedClearance names are `m48_clear_projected_row`, `m48_clear_projected_span`, `m48_projected_family_matrix`, `m48_projected_index_of_rank`, `m48_projected_index_of_tested_exponents`, `m48_projected_family_pivots`, and `m48_projected_family_rank_matrix`.

These repairs align the row lift with the actual domain of `D.Θ` and `Data.IndexLe`. They preserve every prime/place and `p.Coprime ϑ.levelNorm` binder. They do not restrict the argument to identity twists. They repair source interfaces that did not elaborate; no arithmetic compiler success is claimed here.

[M48InterfaceChecks.lean](M48InterfaceChecks.lean) and [M48IdentityOnlyNegative.lean](M48IdentityOnlyNegative.lean) are supplemental arithmetic consumers/negative controls. They are deliberately outside the narrow generic workflow's build scope and require their own exact-source execution.

## 3. S4.04: direct full-Gram construction on the same receipt

[CompletionReceipt.lean](../../Zeta23Arithmetic/Research/Step4Compression/S4/CompletionReceipt.lean) retains the exact public declaration of `height_completion_receipt`. A source-text comparison against baseline blob `ebc0390522fefe03918e964170cdb714a8511442` confirmed an identical theorem header. The prepared source blob is `d613794a74bf861a2ecbbc387edd10e5b402e514`. Header equality is a source check; the new elaborated-type regression remains pending.

The proof now constructs `FullDefectCompletion` directly from `w := r.completion`, using `m49_full_covolume w`, `m49_price_quarter w`, and
`Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit r.prefix.d_pos`.
The original budget proof is unchanged. The import is narrowed from `SharedCompletionSuppliers` to `M49TaggedCore` plus `S3.LongFormsOfRowPos`.

The exact existing full-Gram helper is:

~~~lean
theorem m49_full_covolume (w : M49FixedCompletion D n y V δ) :
    ∀ σ, covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ w.z)) σ ≤ exp (V+m49Q D w.k) := by
  intro σ
  rw [show D.Θ 1 ∘ (y ⊕ᵥ w.z) =
    (D.Θ 1 ∘ y) ⊕ᵥ (D.Θ 1 ∘ w.z) from (Sum.comp_elim ..)]
  exact covolumeSq_elim_le (m49_complement_norm w σ) (w.prefix_cov σ)
~~~

Its baseline source is `M49HeightReceipts.lean`, blob `cc90a6e835b08acf2e19116155cd63c0cdc56c9d`. This is Fischer/Hadamard on the actual conjugated `covolumeSq` family for every embedding. It uses no Schur inverse. The new S4.04 proof body no longer calls `m25_defect_of_paid_quotient`, `quotient_of_tagged_row_pos`, or its `m49_schur_price` dependency. This observation is about the declaration's proof construction, not a measured saving for the complete transitive imported environment.

The unchanged witness identities are:

| Quantity | Actual source |
|---|---|
| Prefix, complement and dimension | `y = r.prefix.w.basis.y`, `z = w.z`, `n = r.prefix.w.basis.n`, `k = w.k`; `w.independent` and `w.dim_eq` refer to this concatenation. |
| Ordinary and index prices | `V = m49PrefixV D r.prefix = n*(H-mr+L)`; `δ = m49PrefixDelta D r.prefix = used.card*finrank ℂ D.Column*D.budget`. |
| Fitting family and local data | `θ = w.θ`, period `w.period`, `γ(ι) = period(θ ι)/period(1)`, `e = w.e`, and `Λ = m49Lattice D θ`. No new witness is chosen. |
| Complement price | `Q = k*(D.x^99 + D.x₁^2*D.b^2)`; `g = ((2*D.m*D.m : ℕ) : ℝ)*(2*(D.t : ℝ)*D.x^999)`. |
| Original public budget | `K = D.b^3/4`, `J = 0`, and `Q+k*g ≤ k*K+J`. The available eighth-price bound does not replace the original quarter-price interface. |
| Backward height | The same `w.fit` and the same prefix's `r.prefix.d_pos` feed the row-positive comparison theorem. |

The local pairing still uses the two conjugate-place matrices and costs `2*δ + k*g`. No equality between the two conjugate scalar norms is assumed. The direct full-Gram bound handles empty/singular blocks without division; the selected S4 star path still requires its original positive prefix rank.

The existing `trace_common_period` chooses a period before every possible prefix at a datum. This patch preserves that source and does not change shared period/full-basis files.

[S4CompletionExpected.lean](S4CompletionExpected.lean) transcribes the pre-edit public statement into a separate definition, without using the candidate theorem. [S4CompletionExactCheck.lean](S4CompletionExactCheck.lean) includes a literal consumer, rigid universe-arity and elaborated-type comparison, and `#print axioms`. These are **new pre-edit regression fixtures**, not original frozen intake fixtures. They are excluded from the generic-only execution because their imports require the arithmetic cone.

## 4. Nine new generic support roots

All nine roots are in `Zeta23.Step4Compression.Common`.

| File | Root | Mathematical scope |
|---|---|---|
| [ValuationQuotientPivots.lean](../../Zeta23/Step4Compression/Common/ValuationQuotientPivots.lean) | `exists_irredundant_integral_span_mod` | Select a finite subfamily irredundant modulo an integral target submodule, with the same integral span after adjoining the target; prove field linear independence by valuation elimination. |
| Same | `exists_quotient_pivot_matrix` | Choose those pivots before scalar clearing factors and extend any supplied pivot factors to the caller's full original list. |
| Same | `integral_span_recombination_matrix` | Extend any supplied clearing matrix `B` on a quotient-spanning subfamily to the full list, with determinant exactly `B.det`. |
| Same | `exists_quotient_pivot_recombination_matrix` | Select irredundant pivots before any clearing matrix; every later matrix on them lifts with its determinant unchanged. |
| [PivotDeterminantPrice.lean](../../Zeta23/Step4Compression/Common/PivotDeterminantPrice.lean) | `norm_map_pow_eq_exp_price` | From `‖σ π‖ = exp(-ell)`, obtain `‖σ(π^e)‖ = exp(-e*ell)`, including `e=0`. |
| Same | `integral_span_clearing_matrix_price` | Preserve individual scalar-factor logarithmic prices and sum them when extending the clearing matrix. |
| Same | `integral_span_clearing_matrix_pow_price` | Preserve the exact sum of prime-power pivot exponents and its logarithmic determinant price. |
| Same | `exists_quotient_pivot_matrix_pow_price` | Combine irredundant quotient-pivot selection with the exact prime-power price, conditional on actual clearing of those pivots. |
| Same | `integral_span_recombination_matrix_price` | Preserve the measured determinant-price bound of an arbitrary, potentially non-diagonal, pivot matrix. |

Here `N` is an `O`-submodule of the vector space, not a vector subspace over the field `K`. No `K`-vector-space quotient by `N` is used. Minimal finite generators modulo `N` are selected by removing redundant rows. Valuation max-coefficient elimination proves independence of a minimal selection.

For arbitrary pivot clearing matrix `B`, the full matrix is a reindexing of a block matrix with diagonal blocks `B` and `I`, zero upper-right block, and integral lower-left coefficients. Its determinant is exactly `det B`. There is no inverse of `B`, so the construction includes empty and dependent input lists and preserves any improvement already present in the pivot block.

The logarithmic unit in the p-adic application is `ell = log p`. A determinant exponent `E` costs `E*log p`, not `E`. The more general scalar and arbitrary-matrix price statements do not assume discrete valuations or integer-valued prices.

The new [GenericSupportChecks.lean](GenericSupportChecks.lean) contains literal consumers for all nine declarations, an exponent-zero check, an impossible nonpositive determinant-norm bound, and axiom printers. These are new local consumers, not replacements for the frozen S4 expected fixtures.

## 5. Exact synthetic controls and why both refinements matter

The persistent JavaScript rerun completed **152 explicit exact assertions across 28 synthetic rational fixtures**, using primes 2, 3, 5 and 7. The implementation uses BigInt rational arithmetic and Bareiss determinants, with independent Smith valuations obtained from gcds of all minors. Four integral-shear invariance checks are included. The observed receipt is [finite-controls-local.json](finite-controls-local.json); the executable is [controls.mjs](controls.mjs).

| Fixture at a prime p | Checked determinant exponent | What it distinguishes |
|---|---:|---|
| `p^-3 e1`, `p^-3 e1 + e2` | 3, instead of separately charging 6 | Field-independent nonintegral rows can be redundant modulo the integral target. |
| `p^-3 e1`, `p^-3 e1 + p^-1 e2` | 4, instead of separate pivot charges totaling 6 | Even irredundant pivots can need a non-diagonal clearing matrix to retain their actual price. |
| Seven repeated rows | 3, instead of 21 | The caller's list length is not the quotient denominator count. |
| Empty family | 0; determinant 1 | Empty families remain in the contract. |
| Integral family | 0 | No denominator charge is invented for integral rows. |
| Distinct elementary exponents 4 and 1 | 5, instead of rank-times-maximum 8 | Individual elementary-divisor prices must be retained. |
| Integral columns mapped by `p^-2 I₂` | Input 0, output 4 | A column index cannot be transferred through an unproved nonintegral physical map. |

These controls validate finite rational arithmetic and the identified shortcuts' failure modes. They do not instantiate actual `Data`, test multifold twists, prove an arithmetic budget, or typecheck Lean.

Recorded SHA-256 values:

- `controls.mjs`: `bc003d45bf805dc3eb25af328f046f04019c29ef416a8c0ff636de62d70e308e`.
- `finite-controls-local.json`: `69d4e7b4241d9fd16552a08bf13545e8a055abdc7309d007a3708a22c1f62f47`.

## 6. Exact unresolved contracts

### Universal normalization

The original universal objective remains:

~~~lean
∀ (P : Parameters) (D : Data P), Nonempty (M48Normalization D)
~~~

The record in `M48ShortWitnessData.lean` fixes `q : ℚ`, `0 < q`, a set `S ⊆ D.integralRamified`, and `span ℂ S = ⊤`. Its ordinary bound holds for every specified translate and complex embedding. Its index field is:

~~~lean
index_bound : ∀ (t : Finset D.G) n (y : Fin n → D.rows),
  (∀ i, y i ∈ Set.image2 (fun s φ => m48ScaledMap D q s φ)
    (t : Set D.G) D.integralRamified) →
  D.IndexLe y (t.card*finrank ℂ D.Column*D.budget)
~~~

The same `q` precedes every `t,n,y`; there is no independence or nonempty-family assumption. `Data.IndexLe` then requires one loss function with every finite sum bounded, and for every prime, padic place, multifold twist, and coprimality hypothesis, a matrix over the embedding valuation ring that recombines those exact physical rows integrally with the required determinant norm.

`taggedSupply_iff_normalization_via_trace` identifies this input after the retained trace-period and M47 selection constructions. Current `m50_tagged_supply_of_m48_hybrid` uses the retained `exists_indexDvd_Bmu_divisible` in its hard branch. Ordinary norm construction still uses seesaw, short ramified-column span, ordinary gauge, height and allowed-loss estimates. An interface repair does not turn these retained inputs into independent arithmetic.

### Selected-index alternative

The separate selected-family target is literally:

~~~lean
def M48SelectedIndexSupply : Prop :=
  ∀ (P : Parameters) (D : Data P), ∃ (w : M48SelectedPrefix D) (δ : ℝ),
    δ ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget ∧ D.IndexLe w.y δ
~~~

There is no extra `0 ≤ δ` premise in this target; it follows from `Data.IndexLe` by taking the empty finite sum. The target asks for one admissible selected witness at each datum. It does not assert the all-family field of `M48Normalization`.

A concrete sufficient input, still missing, is to choose that same `w` and a prime-only price function on the literal set

~~~lean
m48ExceptionalPlaces D =
  (insert D.N (D.nonsplitPrimes.filter D.IsServed)).filter
    (fun p => ¬D.isUnmarkedScalePrime p)
~~~

and supply clearing matrices for all places and `ϑ : D.MFoldTwist` prime to the local prime, with nonnegative prices and

~~~lean
w.t.card * finrank ℂ D.Column * (D.allowedLoss D.N * log D.N) +
  ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, price p
    ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget
~~~

The matrix may depend on the local place and twist; the chosen `w`, rational `q`, physical rows `w.y`, and prime-only budget must remain fixed. This is a sufficient served-prime input to the selected route, not a claimed equivalence with universal normalization.

The existing `m48_exact_short_of_served_places` yields `ExactShort D` from this input. The selected prefix only promises the original near-span threshold `(1-4/b²)d`. S4.04 currently consumes an `M49TaggedReceipt` containing the stronger `M48StrongPrefix`, with its quartic rank budget. Consequently, proving the selected-index target alone must not be reported as discharging the present S4.04/.06 interface.

The explicit served-prime example `d=9239, p=535919` rejects the budget obtained by charging row dimension times the loose common clearing exponent. It does not lower-bound the optimal index of the actual rows and is not a counterexample to the desired optimal determinant estimate. B051/B052 supply research audits and column information with unresolved depth/projector/actual-map joins; their conclusions cannot be substituted for that physical-row theorem.

## 7. All eleven S4 units

Every root below has a source body at the base, even where an older frozen inventory says NOT_IMPLEMENTED. The table records source and mathematical disposition; it does not award compiler or independence qualification. Root names have prefix `Zeta23Arithmetic.Research.Step4Compression.S4`.

| Unit | Root and actual file | Available body and dependency disposition | Expected-type/evidence scope |
|---|---|---|---|
| S4.01 | `defect_priced_height_cancel`; HeightCancellation.lean | Conditional multiplication of forward and reciprocal heights for the identical nonzero volume family. It constructs no completion. | Frozen `Step4PR333Expected.AdditionalWeighted.S401`; arithmetic-height replay pending. |
| S4.02 | `defect_priced_scalar_bound`; DefectHeight.lean | Generic scalar consequence of `n+k=d`, the height lower bound and short upper bound; no division. | Frozen `Step4PR333Expected.Generic.S402`; this handoff adds no new qualification of that root. |
| S4.03 | `star_of_defect_budget`; DefectHeight.lean | Positive-rank cancellation using both the scalar inequality and budget. | Frozen `Step4PR333Expected.Generic.S403`; this handoff adds no new qualification of that root. |
| S4.04 | `height_completion_receipt`; CompletionReceipt.lean | Conditional same-tag source join from `r : M49TaggedReceipt D`; now direct full-Gram with original quarter price. No independent receipt supply is constructed. | Original intake is a prose source join; new pre-edit exact-type regression is provided and remains pending. |
| S4.05 | `heightLe_volume_rows_defect_priced`; IndependentSupplier.lean | Projects .06's exact `n,k,y,V,δ,K,J`. Existing source uses the hybrid supply. | Target `FullDefectHeightSupply`; independent universal supplier remains open. |
| S4.06 | `defect_budget_admissible_scales`; IndependentSupplier.lean | Obtains one hybrid tagged receipt for each `P,D`; .04 proves height and budget on that same witness. | Target `FullDefectSupplier`; independent universal supplier remains open. |
| S4.07 | `star_inequality_via_defect_price`; IndependentSupplier.lean | Uses `defect_supplier_of_full_receipts` and `star_of_defect_receipt`, hence .01–.03. No direct old-star invocation; retained arithmetic arrives through .06. | Original star type is source-spelled and handled by assembly qualification; complete exact-source replay remains pending. |
| S4.08 | `eventually_primeError_le_rpow_via_defect_price`; IndependentSupplier.lean | Uses `parameter_upper_of_star`, `m51_signed_selector_candidate`, and new star for every rebased datum. | Original ε hypotheses and exponent retained; inherits .06 and M51 obligations. |
| S4.09 | `principal_weighted_upper_via_defect_price`; IndependentSupplier.lean | Exact parameter-to-principal-upper adapter applied to .08. | `∀ β, 1/2<β → β<1 → PrincipalWeightedUpper β`; inherits the preceding supplier/upper obligations. |
| I333.S4.C | `rh_of_defect_height_supplier_full`; FullClosure.lean | Registered full conditional consumer from `FullDefectSupplier`; converts to the narrow consumer. That conditional path retains `EndgameReceivers.retained_selector`. | Frozen `Step4PR333Expected.FullDefect.S4C`; narrow helper has `Step4PR333Expected.WeightedSuccessor.I333S4`. No supplier is proved by the conditional arrow. |
| I333.S4.T | `riemannHypothesis_s4_defect_price`; Terminal.lean | Existing composition through .09, hybrid normalization, and M51. | Exact stock `RiemannHypothesis` source type; independent terminal admission remains blocked. |

The actual upper receiver creates `D′` by rebasing `logX₁` and invokes `star P D′`. The universal `∀P D` scope cannot be replaced by a certificate for one initially chosen datum.

Registry drift is explicit: frozen CONTRACTS planned S4.01 in DefectHeight, while the actual registered body is in HeightCancellation; it names the narrow I333.S4.C helper, while CANDIDATES registers the full consumer. CANDIDATES registers four S4 support/conditional roots; later assembly handles the other source bodies. The old inventory is preserved as the frozen contract record.

## 8. Provenance and frozen evidence

The assignment, full reviewed specification, M49, M53 and M54 were read for the completion audit. The local-index work additionally read M48 and B051/B052. The mathematical/source references are:

- [Reviewed mathematical specification](https://docs.google.com/document/d/1kcU6n2hIe9GR8Crp_oQG2h9q6bzSy7sk/edit).
- [M48 normalization](https://docs.google.com/document/d/1trg5GdxfmvT9QrsWY-dSDplesYZtEqWI/edit).
- [M49 completion](https://docs.google.com/document/d/1OGYlEQgwGMfkC8N_6aDkLqLNbgk4xNea/edit).
- [B051 valuation gains](https://docs.google.com/document/d/16V7G-ElxHIlD-XwSFNGrrvof2j-6ITIpfy1q1quIBTM/edit).
- [B052 twisted Hecke/depth](https://docs.google.com/document/d/1eCpW5CjpVDjRZYM0Trmoa7bsog4yYuL_Eq24FN-l61I/edit).
- [M53 normalized completion](https://docs.google.com/document/d/1UX0jfZB0XFlkrWraww-ioq1otLDMwdtR/edit).
- [M54 dual self-test/complement price](https://docs.google.com/document/d/1YCvqQqDXyeVb8Q_w6jZrdN9v3bMVISgW/edit).

Saved-text SHA-256 provenance, not proof receipts:

| Document | SHA-256 |
|---|---|
| Reviewed specification | `1c3e7a0c106dcd0a360250dd6a40ac70e749198c8c53c7e0973611331b278344` |
| M48 | `f52e8c87589b4d5c531ade57b2a8864dbe11afa733d3a0236514e90168db609d` |
| M49 | `77afa434ae6242815e56b91c460a73c8cc8506cc8de27f62c5d5ee28b4336ef2` |
| B051 | `f0a0e49ec85060f6126733262815514256bd9e661728e40b046b69d3075cbc46` |
| B052 | `f90cac5b54516070c029ad88ec4d010d760df1279f2644e0840b10f1b864a37b` |
| M53 | `d0fc3291fc3e49c355957546db4376da175de5139fc3fb92e4676998eb24c04d` |
| M54 | `51c9b33a94bb52160ba88e1337eeb51156d0a6b2746f06045905e95163a1a4ad` |

The B-audits pin archived source `b4e8e58f41fcd8fc9c1df1c9ad6c1a16fc37ffe2` and archive SHA-256 `9bbda896939f8d2f88572e4b61e1ee7bd5555bf9334dd4ffc7aec2a30c9d12f8`. They are research inputs, not current-head elaboration evidence.

Retained arithmetic attribution remains **Alpöge / Claude / Anthropic**, upstream `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. The trace-period branch retains grid surjection/climb, short-grid span and dual tests. The row-positive reciprocal height retains comparison forms, lift-volume arithmetic and product factorization. The new finite algebra does not erase these costs from the arithmetic consumers.

The following original fixtures were fetched at their frozen commits and at the base; their bytes and Git blobs agree:

| Fixture under verification/step4-pr333/expected | Frozen commit | Matching blob |
|---|---|---|
| GenericExpected.lean | `119d2c12183e7950321e66ae37509a5cae0fa236` | `d63725a1a10837e135730afea8114617d4bb8767` |
| AdditionalWeightedExpected.lean | `3a868b8e27a159247391a1b691eb5886a42310fa` | `8f975804b0d865efaa3098cc6db5d9ed3e7538b6` |
| WeightedSuccessorExpected.lean | `e96fb752d658f5e58e22c8773bea74ad020b5c93` | `ffd9fe456cfd3b45a2e9579ba234359e8ec37e52` |
| FullDefectExpected.lean | `08717e391657b470d178fe66041739f5136e6354` | `a87d480fd6cbbb29166c00703a915b7fed79ccd2` |

`CONTRACTS.json` remains blob `35e3a76164f898cb8fac8183827d52e953d46e92`; `PAPER_IMPLEMENTATION.md` remains `e3bdf133614e21017687dc3ea789dee40137ab09`. The packet's `expected/s4/ExpectedTypes.lean` path is not the actual fixture layout at the base.

New S4.04 regression-file SHA-256 values are `1733e60ec0648ca6a47fda40fb32cb71a0a4a75fb81dbf51c63283f6d387ec2d` for S4CompletionExpected.lean and `a484de4d2aff0d65c0baba67af551540f023f79f03aaced909b78d51d4755f86` for S4CompletionExactCheck.lean.

## 9. Qualification ledger and remaining work

| Evidence | Observed scope | What remains unestablished |
|---|---|---|
| Source audit and exact old/new S4.04 header comparison | Completed at the pinned base and prepared source. | Elaborated-type equality, arithmetic compilation and transitive closure. |
| BigInt controls | 152/152 assertions over 28 exact synthetic fixtures passed. | Actual Data, served-prime affordability, multifold instantiation, Lean checking. |
| Assembly source-control suite | 6/6 in regular Python and 6/6 under `-O`, both before the final changes. | Final-tree results and any Lean proof result. |
| New generic support | All nine theorem bodies stock-compiled on the exact working-source tuple in the final diagnostic. The complete generic consumer/axiom/fresh workflow remains incomplete. | Exact consumer completion, axiom/closure audit, fresh/alternate replay; all four M48 repairs, S4.04, suppliers and terminals. |
| Supplemental M48/S4 consumers | Source prepared; excluded from generic execution. | Fresh arithmetic execution, axiom review, negative controls and exact-source closure. |
| Frozen fixture equality | Original source bytes match their pins. | Successful use of those fixtures against this revision's compiled declarations. |

The local workspace first encountered disk exhaustion and then an executor outage. Source candidates and controls were preserved, and the executor subsequently recovered. This explains the separation between completed source/finite-control work and the pending Lean evidence; it is not a mathematical obstruction.

The next mathematical deliverable is the actual served-prime determinant-price theorem described in section 6, with a proof of the physical column-to-row transport and its full multifold/place/coprimality quantifiers. For the original task it must extend to the all-family normalization contract and retain the compatible ordinary bound on the same rational scale. A smaller conditional complement exponent, a chosen synthetic clearing matrix, or a selected ExactShort certificate does not supply that universal theorem.

For qualification, the generic workflow may establish only the nine new generic roots. The arithmetic cone must then be rebuilt separately on the same exact source tuple, followed by the S4.04 regression, original frozen consumers, axiom and dependency-cut evidence, and any required full/alternate kernel gates. Those receipts must distinguish retained/hybrid acceptance from independent supplier acceptance.


## 10. Recorded execution attempts and integration boundary

The initial published review commit was `45d4615d1cf6acb9beb13fc78ea413d591c3331a`, tree `60364373d07679a527b333b8ae6debc5961be559`. Its tree is identical to the first local commit `b0df0bfd982f0e254ff6fdbec23282f70118a6fc`; the different commit identity reflects publication through the GitHub connector. PR #333 was refreshed again during this work and remained at the original `35de178dbbca5700ec884f368ec7849075a296fe`, draft and unmerged.

The first local generic attempt was killed during cache retrieval (`mathlib-cache` exit `-9`). The second attempt retrieved the pinned cache and reached stock compilation, which exposed set/submodule coercion errors in `ValuationQuotientPivots.lean`. Both complete failed-attempt receipts and logs are preserved under [receipts](receipts/). Neither attempt is a qualification pass.

A subsequent source-only proof repair substitutes equal indices directly, gives the reverse span inclusion as a complete term, and makes both finite-universe set coercions explicit. It preserves all nine new theorem statements byte for byte. The repaired quotient source, Git blob `0908bc8e74b5f871ea40964d25e1d0d8d8d1ddd8`, completed a stock build in the exploratory stage. This is a working-source stock result for the four quotient/block declarations, not a full-stage qualification or admission of an S4 unit. The price file now imports the directly defining `Mathlib.Analysis.Complex.Exponential` instead of `Log.Basic`; its declarations use only `Real.exp` and retain their original statements. Legacy import-only probes also exceeded their stated bounds, before producing a result. The final bounded continuation built `PivotDeterminantPrice` in 493 seconds, so all five price bodies and all four quotient bodies have stock compilation evidence. The 600-second supervisor then stopped the process group before `GenericSupportChecks` completed (supervisor exit 124; process exit -15; elapsed 603.541 seconds). The complete run log, supervisor metadata, source patch, unchanged-statement comparison, and source/object hashes are in [final-stock-diagnostic](receipts/final-stock-diagnostic/). This is an exact working-source diagnostic, not a pass of the complete qualification helper and not a new-commit qualification inferred from old objects. A separate axiom-printer attempt timed out after 240 seconds without an axiom report. No fresh-kernel or alternate-kernel result for these roots was obtained.

The existing unmodified alternate-checker preflight exited with code 1 at Bubblewrap network setup: `bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted`. It stopped before the stock/fresh/exporter/nanoda smoke fixtures. [The preflight scope summary](receipts/checker-preflight/scope-summary.json) records the script, tool hashes, invocation and failure. No sandbox setting was disabled and no alternate-kernel pass is claimed.

Six additional exact integer checks of the served-prime fixture passed: primality of 9239 and 535919, `18480 = 2*(9239+1)`, `535919 = 29*18480-1`, `-535919 ≡ 1 (mod 18480)`, and `535919^4619 ≡ -1 (mod 9239)`. [Their receipt](receipts/served-fixture-integers.json) labels these as integer metadata only. They neither compute the actual row index nor instantiate multifold twists, and they are separate from the 152 synthetic assertions.

The four M48 files are shared integration inputs. Their changes are offered on this isolated branch for coordination with S34+ before composition. The S4.04 change uses the existing common period and full-basis construction; it does not edit those S4.Q-owned constructions. No main, integrated/arithmetic branch, original policy, frozen fixture, global claim or manual hold was changed. The new generic-only workflow is not a replacement for the existing arithmetic or alternate acceptance processes.
