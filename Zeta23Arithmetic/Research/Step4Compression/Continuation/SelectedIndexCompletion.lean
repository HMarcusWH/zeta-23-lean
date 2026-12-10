import Zeta23Arithmetic.Research.Step4Compression.Continuation.SelectedIndexBudget
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightScale
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49QuotientReceipt
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PeriodTraceWitness
import Zeta23Arithmetic.Research.Step4Compression.S3.LongFormsOfRowPos
import Zeta23Arithmetic.Research.Step4Compression.S34.JointCompletion

/-! Research candidate, not qualified. The retained normalized period and
row-positive reciprocal estimates keep their original arithmetic provenance.
The selected local index is passed as a literal premise on the original rows. -/

noncomputable section
open Real Module Parameters LevelPlaces.LevelForm
open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
variable {P : Parameters}

/-- The same selected prefix supplies a full quotient witness and the full
defect witness at the same actual completion and price. -/
theorem selected_index_same_family_completion (D : Data P) (w : M48SelectedPrefix D)
    {δ : ℝ} (hd : 0 < D.rowDim)
    (hcap : δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget)
    (hI : D.IndexLe w.y δ) :
    let L := D.logB * D.budget
    let V := w.n * (D.mainHeight - D.m * D.remainder + L)
    ∃ c : M49FixedCompletion D w.n w.y V δ,
      DefectHeightWitness D w.n c.k w.y V δ (D.b ^ 3 / 8) 0 ∧
      FullQuotientCompletion D w.n c.k w.y V δ (m49Q D c.k) (m49G D) ∧
      (D.rowDim : ℝ) * (D.mainHeight - 2 * L) ≤ V + 2 * δ + m49Q D c.k + c.k * m49G D ∧
      (2 * (D.rowDim : ℝ) + w.n) * L + 2 * δ + c.k * (D.b ^ 3 / 8 - D.mainHeight) ≤
        w.n * (D.logB ^ 2 * D.budget) := by
  let L := D.logB * D.budget
  let V := w.n * (D.mainHeight - D.m * D.remainder + L)
  obtain ⟨period, hperiod, hspan⟩ := trace_common_period D
  obtain ⟨c, _⟩ := fixedCompletion_of_relative_span D w.y V δ w.independent hI
    w.covolume period hperiod (hspan w.y)
  have hb : (1000 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb0 : 0 < D.b := by linarith
  have hell : (64 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hB := (Data.HasLogBound.pos D : 0 < D.budget).le
  have hlog : log (1 + D.b ^ 2) ≤ 3 * D.logB := calc
    _ ≤ log (2 * D.b ^ 2) := by
      apply Real.log_le_log (by positivity)
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1000 by norm_num) hb 2
      norm_num at h
      linarith only [h]
    _ = log 2 + 2 * D.logB := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hb0.ne'), Real.log_pow]
      simp [Data.b]
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hδ : δ ≤ 15 * (D.rowDim : ℝ) * L := calc
    _ ≤ 5 * (D.rowDim : ℝ) * log (1 + D.b ^ 2) * D.budget := hcap
    _ ≤ 5 * (D.rowDim : ℝ) * (3 * D.logB) * D.budget := by gcongr
    _ = _ := by dsimp [L]; ring
  have hdim : (w.n : ℝ) + c.k = D.rowDim := by exact_mod_cast c.dim_eq.symm
  obtain ⟨hn, hbudget⟩ := selected_index_eighth_budget D.b D.logB D.rowDim w.n c.k
    L D.mainHeight δ hb hell (by exact_mod_cast hd) (by positivity)
    D.le_of_hasLogBound hdim w.near (m49_raw_main_height_abs P D) hδ
  have hn' : 0 < w.n := by exact_mod_cast hn
  have hbudget' : (2 * (D.rowDim : ℝ) + w.n) * L + 2 * δ +
      c.k * (D.b ^ 3 / 8 - D.mainHeight) ≤ w.n * (D.logB ^ 2 * D.budget) := by
    convert hbudget using 1 <;> dsimp [L] <;> ring
  have hback := Data.s3_heightLe_volume_ratio_sq_of_row_pos c.fit hd
  have hdef : FullDefectCompletion D w.n c.k w.y V δ (D.b ^ 3 / 8) 0 :=
    ⟨c.z, c.θ, m49Gamma D c.period c.θ, c.e, m49Q D c.k, m49G D, m49Lattice D c.θ,
      m49_theta_injective c, c.independent, c.dim_eq, c.fit, (m49_vol_nonzero c).1,
      (m49_vol_nonzero c).2, hback, c.prefix_cov, m49_full_covolume c,
      by simpa using m49_price_eighth c, m49_gamma_nonzero c, m49_gamma_height_donor c,
      c.sum_e, m49_pairing_integral c, m49_recombine c⟩
  have hquot : FullQuotientCompletion D w.n c.k w.y V δ (m49Q D c.k) (m49G D) :=
    ⟨c.z, c.θ, m49Gamma D c.period c.θ, c.e, m49Lattice D c.θ,
      m49_theta_injective c, c.independent, c.dim_eq, c.fit, (m49_vol_nonzero c).1,
      (m49_vol_nonzero c).2, hback, c.prefix_cov, m49_schur_price c, m49_gamma_nonzero c,
      m49_gamma_height_donor c, c.sum_e, m49_pairing_integral c, m49_recombine c⟩
  have hheight := full_quotient_height_receipt P D w.n c.k w.y V δ
    (m49Q D c.k) (m49G D) hquot
  have hl := Common.lower_of_height_receipt D V δ (m49Q D c.k + c.k * m49G D) hheight
  have hl' : (D.rowDim : ℝ) * (D.mainHeight - 2 * L) ≤
      V + 2 * δ + m49Q D c.k + c.k * m49G D := by
    dsimp [L]
    linarith only [hl]
  exact ⟨c, ⟨hn', c.dim_eq.symm, w.independent, hI, le_rfl, hdef⟩, hquot, hl', hbudget'⟩

/-- The S4.06 receiver, without the universal-normalization premise. -/
theorem full_defect_of_selected_index (hs : M48SelectedIndexSupply)
    (hrow : ∀ (P : Parameters) (D : Data P), 0 < D.rowDim) : FullDefectSupplier := by
  intro P D
  obtain ⟨w, δ, hcap, hI⟩ := hs P D
  obtain ⟨c, hdef, _, _, hb⟩ := selected_index_same_family_completion D w (hrow P D) hcap hI
  exact ⟨w.n, c.k, w.y, _, δ, D.b ^ 3 / 8, 0, hdef, by simpa only [add_zero] using hb⟩

/-- The frozen selected aggregate receiver consumes the already proved
selected-index proposition. Its short charge is exactly 2δ. -/
theorem full_aggregate_of_selected_index (hs : M48SelectedIndexSupply)
    (hrow : ∀ (P : Parameters) (D : Data P), 0 < D.rowDim) : FullAggregateSupplier := by
  intro P D
  obtain ⟨w, δ, hcap, hI⟩ := hs P D
  let L := D.logB * D.budget
  let V := w.n * (D.mainHeight - D.m * D.remainder + L)
  obtain ⟨c, hdef, hquot, _, hb⟩ := selected_index_same_family_completion D w (hrow P D) hcap hI
  refine ⟨w.n, c.k, w.y, V, δ, 2 * δ, m49Q D c.k, m49G D, hdef.1,
    c.dim_eq.symm, w.independent, hI, le_rfl, hquot, ?_⟩
  have hp := m49_price_eighth c
  nlinarith only [hp, hb]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
