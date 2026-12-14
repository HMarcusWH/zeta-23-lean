import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PeriodTraceWitness
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49QuotientReceipt
import Zeta23Arithmetic.Research.Step4Compression.S3.LongFormsOfRowPos

/-!
Complete the literal selected prefix after its actual IndexLe receipt is
supplied. One trace period works for every prefix at the datum. The paired
lower bound and Schur receipt use the same fixed completion and fitted
twists. This is a conditional source adapter, not an index supplier or an
aggregate budget proof.

The period, grid, local pairing and reciprocal-height inputs retain the
Alpöge / Claude / Anthropic attribution and upstream source pin
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207.
This additive candidate has not been compiled or independently qualified.
-/

noncomputable section
open Real Module Parameters LevelPlaces.LevelForm
namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

/-- An arbitrary fixed completion, including an empty prefix, yields the
actual quotient receipt when the source's row dimension is positive. -/
theorem fixed_completion_quotient_of_row_pos
    {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n y V δ) (hrow : 0 < D.rowDim) :
    FullQuotientCompletion D n w.k y V δ (m49Q D w.k) (m49G D) :=
  ⟨w.z, w.θ, m49Gamma D w.period w.θ, w.e, m49Lattice D w.θ,
    m49_theta_injective w, w.independent, w.dim_eq, w.fit, (m49_vol_nonzero w).1,
    (m49_vol_nonzero w).2, Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit hrow,
    w.prefix_cov, m49_schur_price w, m49_gamma_nonzero w, m49_gamma_height_donor w,
    w.sum_e, m49_pairing_integral w, m49_recombine w⟩

/-- The direct full-Gram price and reciprocal height are paired on the
same fitted twists; no second completion or old long theorem is selected. -/
theorem fixed_completion_paired_lower_of_row_pos
    {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n y V δ) (hrow : 0 < D.rowDim) :
    (D.rowDim : ℝ) * (D.mainHeight - 2 * (D.logB * D.budget)) ≤
      V + 2 * δ + m49Q D w.k + (w.k : ℝ) * m49G D := by
  have forward : HeightLe
      (V + 2 * δ + (m49Q D w.k + (w.k : ℝ) * m49G D))
      (fun ι => D.𝔷 (w.θ ι) / D.𝔷 1) := by
    convert m49_forward_height w using 1 <;> ring
  have paired := S4.defect_priced_height_cancel D.rowDim D.mainHeight
    (D.logB * D.budget) V δ (m49Q D w.k + (w.k : ℝ) * m49G D)
    (fun ι => D.𝔷 (w.θ ι)) (D.𝔷 (1 : D.MFoldTwist))
    (m49_vol_nonzero w).1 (m49_vol_nonzero w).2
    (Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit hrow) forward
  linarith only [paired]

/-- Positivity of an actual selected prefix follows from its original
near-spanning inequality, without adding a field to M48SelectedPrefix. -/
theorem selected_prefix_length_pos {P : Parameters} (D : Data P)
    (w : M48SelectedPrefix D) : 0 < w.n := by
  have hb : (1000 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb0 : 0 < D.b := by linarith only [hb]
  have hsq : (4 : ℝ) < D.b ^ 2 := by
    have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1000 by norm_num) hb 2
    norm_num at hs
    linarith only [hs]
  have hfrac : (4 : ℝ) / D.b ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hb0)).mpr hsq
  have hrow : (0 : ℝ) < D.rowDim := by
    exact_mod_cast D.m47_actual_positive_row_candidate
  have hn : (0 : ℝ) < w.n :=
    (mul_pos (sub_pos.mpr hfrac) hrow).trans_le w.near
  exact_mod_cast hn

/-- One common period is fixed before every selected family. An IndexLe
receipt then completes that same family and supplies its quotient, paired
lower bound and eighth complement price. The missing global index budget
is not assumed to be proved by this construction. -/
theorem selected_prefix_common_completion {P : Parameters} (D : Data P) :
    ∃ c : D.MFoldTwist → ℂˣ,
      D.CostsSquares (2 * D.m * D.m) (c ·) ∧
      ∀ (w : M48SelectedPrefix D) (δ : ℝ), D.IndexLe w.y δ →
        ∃ z : M49FixedCompletion D w.n w.y
            (w.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) δ,
          z.period = c ∧ 0 < w.n ∧
          FullQuotientCompletion D w.n z.k w.y
            (w.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) δ
            (m49Q D z.k) (m49G D) ∧
          (D.rowDim : ℝ) * (D.mainHeight - 2 * (D.logB * D.budget)) ≤
            w.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
              2 * δ + m49Q D z.k + (z.k : ℝ) * m49G D ∧
          m49Q D z.k + (z.k : ℝ) * m49G D ≤ (z.k : ℝ) * (D.b ^ 3 / 8) := by
  obtain ⟨c, hc, hspan⟩ := trace_common_period D
  refine ⟨c, hc, ?_⟩
  intro w δ hI
  obtain ⟨z, hz⟩ := fixedCompletion_of_relative_span D w.y
    (w.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) δ
    w.independent hI w.covolume c hc (hspan w.y)
  exact ⟨z, hz, selected_prefix_length_pos D w,
    fixed_completion_quotient_of_row_pos z D.m47_actual_positive_row_candidate,
    fixed_completion_paired_lower_of_row_pos z D.m47_actual_positive_row_candidate,
    m49_price_eighth z⟩

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
