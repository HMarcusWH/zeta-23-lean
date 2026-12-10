# R3 S3 source-chain handback — qualification pending

**Source snapshot:** `f5ac334fa0abf6cc567cb8df5ff13cf487718799`, tree `5aa7ddaf8f4c6c945aedc62c17f75c464014812d`; compact Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. This is a source review, with no new mathematics, compilation, or supplier admission.

## 1. Exact original four-root chain

Write `c = finrank ℂ D.Column`, `d = D.rowDim`, and `Rₛ = (D.projectedPoincare s).range`. The four selected declarations are in namespace `Zeta23Arithmetic.Research.Step4Compression.S3`:

| Contract | Root | Literal obligation |
| --- | --- | --- |
| S3.09 | `data_rowdim_pos_independent` | `∀ {P} (D : Data P), 0 < D.rowDim` |
| S3.11::direct-enough | `enough_forms_via_projected_coverage_direct` | `∀ {P} (D : Data P), ExactEnough D` |
| S3.12::direct-enough | `exists_family_covolumeSq_le_via_projected_coverage_direct` | `∀ {P} (D : Data P), ExactShort D` |
| I333.S3.T::direct-enough | `riemannHypothesis_s3_projected_coverage_direct` | `RiemannHypothesis`, through the same-datum short/long/star receivers |

`ExactEnough D` retains `c>0`, `d>0`, and one finite `t : Finset D.G` satisfying

\[
|t|c\le 5d\log(1+b^2),\qquad
(1-4/b^2)d\le\dim_{\mathbf C}\bigvee_{s\in t}R_s.
\]

`ExactShort D` retains one independent family `y : Fin n → D.rows`, `n ≥ (1−4/b²)d`, a charge `δ ≤ 5d log(1+b²) D.budget` with `D.IndexLe y δ`, and, **for every embedding σ**, the original bound

\[
\operatorname{covolumeSq}(D.\Theta 1\circ y,\sigma)
\le \exp\!\bigl(n(D.mainHeight-D.m\,D.remainder+D.logB\,D.budget)\bigr).
\]

No positive-rank, spectral-certificate, coordinate-metric, or affordability premise is appended to these original targets. The conditional normalization receiver takes its premises internally; the public family root supplies them. [S1]

**S3.09 is a wrapper, not an extra downstream hypothesis.** Its body is exactly `fun D => D.m47_actual_positive_row_candidate`. Direct enough-forms calls that same `Data` callee through `m47_exact_enough_candidate`; the terminal extracts positivity from `(enough_forms_via_projected_coverage_direct D).2.1`. A correct downstream dependency graph therefore needs the shared positive-row callee, not the S3.09 wrapper name. The terminal passes this very `hrow` into `s3_integral_forms_long_of_row_pos` and `star_of_exact_covolume`. [S2]

## 2. Required arithmetic inputs and dependency cuts

The row-positive path uses `m47_good_image_rank`, `m47_kernel_rank_bound`, `m47_family_mass_le`, and `m42_orthonormal_diag_charge`, joined to actual `Fits.m21_normalized_gram` (F1) and `Fits.m21_bad_mass` (F2). The source join retains `columnCoords`, `petersson_poincare`, `Space.inner_formRep`, central good idempotents, `bad_share_le`, and the positive level measure. It obtains `(1−5b⁻⁴)c ≤ d`; column nontriviality and `b ≥ 1000` yield positivity. This particular row proof does not need F3. [S3]

Direct enough-forms additionally needs the actual F3/F4 trace chain: `Fits.m21_normalized_energy`, `Filling.sum_le_of_positive_type`, `Fits.m21_positive_range`, `Fits.m42_unramified_trace`, and the retained `Data.finrank_rows_le_mass`; then `m24_actual_ramified_range`, `m24_actual_gain_of_comap`, `m24_ramification_scalar`, and original `ramifyingOp_finrank_comap_and_short`. The literal nested-range loss is at most `c/(1000 b⁴)`. It changes the averaged Petersson test estimate's error coefficient to `1001/1000`, keeping the same actual ranges. `m47_actual_distinct_gain103_candidate` then feeds `m23_exact_enough_of_paid_gain` and `m47_exact_enough_candidate`. Importing spectral modules does not make their theorem values proof inputs to this direct route. [S4]

The unchanged narrow policy requires these suppliers **per root**, with authenticated declaration origins. Every original root excludes `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`; old `Data.enough_forms`, `Data.finrank_rows_ne_zero`, `Data.ramifiedColumns_fill_rows`, `Filling.Fits.exists_translate_finrank_comap_le`, `exists_few_translates`, `Data.exists_family_covolumeSq_le`, `Data.integral_forms_long`, `Data.heightLe_volume_ratio_sq`, `star_inequality`, `eventually_primeError_le_rpow`, and the three old M49 assembly receipts. Enough/family/terminal also exclude `Data.m43_actual_isotypic_candidate`. These checks concern the transitive **type, value, structural, and accounted-instance** channels, not merely imports or direct body text. Actual compiler-exported closure remains required. [S5]

## 3. Precisely retained `Data.short_forms`

The family root uses `m48_retained_normalization_candidate`, whose body is `m48_normalization_of_literal D D.short_forms`, then `m48_exact_short_of_enough_normalization`. This retains the original positive rational `q`, exact maps `q • D.projectedPoincare`, an integral spanning source set, every-embedding norm bounds, and the original all-family `IndexLe` supplier. Tagged basis extraction and the new enough-forms witness produce the exact family contract. Attribution is **Alpöge / Claude / Anthropic**, `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. [S6]

The permission is the retained short normalization in the family/terminal route; it is not an independent replacement of that arithmetic. The original policy does not globally forbid `Data.short_forms`, and explicitly requires it for family/terminal. The seven supplemental rank/physical roots instead explicitly forbid it.

**Transitive source concern:** the original long-form route contains the real chain `heightLe_volume_ratio_sq → heightLe_liftVolume_ratio → exists_comparison_forms → finrank_rows_ne_zero → ramifiedColumns_fill_rows → Fits.exists_translate_finrank_comap_le`. Original `ComparisonForms.lean:219` uses the old row-positive proof to establish its scalar is nonzero. The current S3 comparison/long-form files replace that step using the supplied `hrow`; accepting the old route through another callee would violate the cut. [S7]

I inspected `short_forms` and its seesaw, short-column spanning, good-projector norm/integrality, local index-divisibility, and allowed-loss-sum callees. I found no concrete forbidden value route through those inspected bodies. This is **not a transitive closure certificate**. In particular, absence of `Data.enough_forms` from the immediate `short_forms` body cannot certify independence. The terminal also retains the named coarse height estimate and `retained_selector`; those attributions remain visible. [S6–S7]

## 4. Seven supplemental roots: actual maps and physical transport

The three `M47ActualMapRank` roots retain, for **every** actual translate `s`,

\[
\left(1-\frac{5001}{1000}b^{-4}\right)c
\le \dim_{\mathbf C}\operatorname{range}(D.projectedPoincare\ s),
\]

then positive rank and map nonvanishing. F1/F2 preserve the good image itself; central translation and nonzero scalar changes preserve its rank; F4 pays the ramification loss. Their literal fixture predates the candidate at `e7d644a…`. [S8]

The four `M47ActualPhysicalMapRank` roots keep the **caller’s same** `q : ℚ` and `hq : 0 < q`. Original `iotaAtLevel_injective` and `Θ ϑ = iotaAtLevel ϑ ∘ₗ rows.subtype` give exact rank preservation for
`Θ ϑ ∘ₗ ((q : ℂ) • projectedPoincare s)` for **every `ϑ : D.MFoldTwist`**, and hence the same lower bound, positivity, and nonzero conclusion. No M48 normalization is used. [S9]

The coordinate root is specifically **Θ₁**: `m47LiftedRows = (Θ 1).range`, `m47LiftMap = (Θ 1).rangeRestrict`. For the caller’s fixed bases of ramified columns and this physical range, `toMatrix` has a nonzero complex entry. It neither selects new bases nor asserts a common all-twist coordinate metric. Its fixture was frozen at `f479810…` before candidate authorship. The seven-root policy requires the actual F1/F2/F4 suppliers, original all-twist injection for each physical root, and all 40 specified exclusions. [S9–S10]

## 5. R3-02: genuine remaining quotient affordability

Existing B051/B052 transfer roots retain the same rational scale, selected translate set, and caller family. Their additional hypotheses remain: the prime/place, full mark where used, exact valuation of `q`, integral-source membership, and coprimality of the twist conductor. These hypotheses do not follow from complex nonvanishing. [S11]

For `O = embValRing`, let `K` be the ramified preimage of the marked image plus jet-clearing lattice, `f = (q • projectedPoincare s).restrictScalars O`, and `Nϑ` the preimage of integral physical forms under Θϑ. The existing proof establishes

\[
K+\ker f\ \subseteq\ f^{-1}(N_\vartheta).
\]

Thus the tested least source depth bounds physical clearing depth **from above**. Theta injectivity identifies the zero kernel, not the entire integral preimage; it does not prove the reverse lattice inclusion. Positive complex rank or a nonzero complex coordinate also does not force a nonzero quotient pivot: the chosen eligible rows may all be integral. [S11]

Existing pivot matrices measure
`Eₚ = ∑ j ∈ J, min (v j) (D.m48ProjectedClearance p)` and determinant `p^Eₚ`. What remains is a uniform price function for the **same selected family**, bounding these surviving quotient-depth costs at every required place/twist and paying

\[
\sum_{p\in\mathrm{exceptional}} price(p)
\le 5d\log(1+b^2)D.budget.
\]

The served-place receiver separately retains the explicit level-prime charge. Cross-translate relations belong to the actual combined source map, not just its individual kernels. B052’s original intertwining hypothesis and source factor `(z + κ*m + y)*(Nat.card X*Nat.card I)` cannot be replaced by complex rank. No discrete-valuation or uniformizer assumption on `embValRing` is introduced. This quantitative quotient obligation is distinct from qualifying the already-written source chain. [S11–S12]

## 6. Evidence boundary at this draft

At **95ce9fd…**, actual execution for scope `s3-kernel-rank`—the generic root `m47_kernel_rank_bound`—passed stock exact-type/binder/axiom controls, four-channel closure and its narrow policy, fresh stock-kernel replay, and the corrected identical-path raw-object/closure repeat. The unchanged alternate gate stopped at real sandbox preflight: `bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted`. It did not produce Nanoda/default-kernel acceptance. [E1]

These receipts do not transfer automatically to **f5ac334…**, nor qualify `Data.m47_actual_positive_row_candidate`, the original four-root chain, or the seven actual/physical roots. At the drafting handoff, direct4 was executing its first actual prerequisite; the target roots had not compiled. Hosted run `48467595049` was reported queued. All further compiler/closure/checker results remain pending; no RH, independent-supplier, full-qualification, or independent dependency-rebuild claim is made.

### Source and evidence references

All source references below concern the f5ac334… snapshot. Line references in prose are review anchors, not compiler evidence.

- **S1:** [EndgameDefinitions.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Common/EndgameDefinitions.lean), definitions `ExactEnough`, `ExactShort`, `ExactLong`; [Targets.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/S3/Targets.lean).
- **S2:** [IndependentSupplier.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/S3/IndependentSupplier.lean), lines 14–25; [Terminal.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/S3/Terminal.lean), lines 10–17.
- **S3:** [M47ActualRowRank.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean), lines 17–82.
- **S4:** [M42FillingTrace.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M42FillingTrace.lean); [M42ActualTrace.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M42ActualTrace.lean), lines 29–167; [M47DirectEnough.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M47DirectEnough.lean), lines 68–123.
- **S5:** [S3_NARROW_POLICY.json](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/verification/step4-pr333/r3-s3-followup-20261210/S3_NARROW_POLICY.json), four original per-root profiles and exact origin bindings.
- **S6:** [M48RetainedShort.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48RetainedShort.lean), lines 3–20; [M48ShortWitness.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitness.lean), lines 19–36 and 120–125; [original ShortAndEnough.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean), lines 138–176.
- **S7:** [original ComparisonForms.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/New/Rows/ComparisonForms.lean), lines 208–220; [ComparisonFormsOfRowPos.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/S3/ComparisonFormsOfRowPos.lean); [LongFormsOfRowPos.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/S3/LongFormsOfRowPos.lean), lines 19–79; [EndgameReceivers.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Common/EndgameReceivers.lean), lines 36–97.
- **S8:** [M47ActualMapRank.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualMapRank.lean).
- **S9:** [M47ActualPhysicalMapRank.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualPhysicalMapRank.lean); [ChainNorms.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/New/Exchange/ChainNorms.lean), lines 61–63; [M47PhysicalOrbitDefs.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M47PhysicalOrbitDefs.lean), lines 22–31.
- **S10:** [RankPhysicalRoots.json](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/verification/step4-pr333/r3-s3-followup-20261210/RankPhysicalRoots.json).
- **S11:** [M48PhysicalIndexTransfer.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalIndexTransfer.lean), lines 25–109 and 164–190; [M48PhysicalIndexExamples.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalIndexExamples.lean), lines 15–37; [M48ServedClearance.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ServedClearance.lean), lines 150–185.
- **S12:** [M48SelectedPrefix.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48SelectedPrefix.lean), lines 91–108 and 147–160; [ElementaryDivisors.lean](sandbox:/workspace/scratch/a579a155ea87/zeta-23-lean/Zeta23Arithmetic/New/TwistedHecke/ElementaryDivisors.lean), lines 225–232.
- **E1:** [M47 narrow-cut summary](sandbox:/workspace/scratch/a579a155ea87/followup-evidence/m47-actual-cut-summary.json); [identical-path repeat](sandbox:/workspace/scratch/a579a155ea87/followup-evidence/kernel-identical-path-repeat.json); [fresh replay](sandbox:/workspace/scratch/a579a155ea87/followup-evidence/kernel-qualified-a/fresh-kernel.json); [alternate preflight log](sandbox:/workspace/scratch/a579a155ea87/followup-evidence/kernel-qualified-a/alternate-preflight.log). The earlier different-path comparison failed; it is not the successful repeat receipt.
