import Zeta23Arithmetic.Research.Step4Compression.Continuation.WholeSourceNormalization

/-! Research candidate: construct the fixed completion from the discounted
index at the scale of the whole-source normalization. The ordinary generator,
period, and reciprocal-height inputs retain their original attribution. -/

noncomputable section
open Finset Module Parameters Real Submodule LevelPlaces.LevelForm
open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
variable {P : Parameters}

/-- Choose the common normalization and the trace-backed period, then extend the
actual tagged strong prefix with its discounted local matrices. The full-Gram
complement is charged at the original quarter price. -/
theorem whole_source_discounted_completion (D : Data P) :
    ∃ N : M48Normalization D,
      (∀ l [Fact l.Prime], ‖(N.q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l) ∧
      (∀ (t : Finset D.G) (n : ℕ) (y : Fin n → D.rows),
        (∀ i, y i ∈ Set.image2 (fun s a => m48ScaledMap D N.q s a)
          (t : Set D.G) D.integralRamified) →
        D.IndexLe y ((128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2)) *
          t.card * finrank ℂ D.Column * D.budget)) ∧
      ∃ period : D.MFoldTwist → ℂˣ,
        D.CostsSquares (2 * D.m * D.m) (period 1) ∧
        ∃ (t : Finset D.G) (A :
            letI : AddCommGroup D.ramifiedColumns := m48RamifiedColumnsAddCommGroup D
            M48TaggedBasis (m48ScaledMap D N.q) N.S t),
          let V := A.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)
          let δ := (128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2)) *
            A.used.card * finrank ℂ D.Column * D.budget
          ∃ w : M49FixedCompletion D A.n A.y V δ,
            w.period = period ∧
            DefectHeightWitness D A.n w.k A.y V δ (D.b ^ 3 / 4) 0 ∧
            (2 * (D.rowDim : ℝ) + A.n) * (D.logB * D.budget) + 2 * δ +
              w.k * (D.b ^ 3 / 4 - D.mainHeight) ≤ A.n * (D.logB ^ 2 * D.budget) := by
  classical
  letI : AddCommGroup D.ramifiedColumns := m48RamifiedColumnsAddCommGroup D
  letI : Module.Finite ℂ D.Column := Module.Finite.equiv D.columnCoords.symm
  letI : Module.Finite ℂ D.ramifiedColumns := Module.Finite.range (D.ramifyingOp univ)
  obtain ⟨N, hval, hsharp⟩ := m48_whole_source_normalization D
  obtain ⟨period, hperiod, hspan⟩ := trace_common_period D
  obtain ⟨t, hcost, hrank⟩ := D.m47_strong_selection_candidate
  obtain ⟨A⟩ := m48_tagged_basis_exists (m48ScaledMap D N.q) t N.S N.spanning
  have hrange (s : D.G) := m48_scaled_range D N.q N.q_pos s
  have horiginal : span ℂ (Set.range A.y) = ⨆ s ∈ t, (D.projectedPoincare s).range := by
    rw [A.row_span_original]
    simp_rw [hrange]
  have hdimOriginal : A.n = finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) :=
    A.row_dim_original.trans
      (congrArg (fun K : Submodule ℂ D.rows => finrank ℂ ↥K)
        (A.row_span_original.symm.trans horiginal))
  rw [← hdimOriginal] at hrank
  have hmember (i : Fin A.n) : A.y i ∈ Set.image2 (fun s a => m48ScaledMap D N.q s a)
      (A.used : Set D.G) D.integralRamified :=
    ⟨(A.tag i).1, (A.used_iff _).mpr ⟨i, rfl⟩, A.a (A.tag i).2,
      N.integral (A.column_mem _), (A.row_eq i).symm⟩
  let V := A.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)
  let δ := (128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2)) *
    A.used.card * finrank ℂ D.Column * D.budget
  have hindex : D.IndexLe A.y δ := hsharp A.used A.n A.y hmember
  have hcov : ∀ σ, covolumeSq (D.Θ 1 ∘ A.y) σ ≤ exp V := by
    intro σ
    apply covolumeSq_le
    intro i
    rw [A.row_eq i]
    exact N.norm_bound _ (A.column_mem _) _ σ
  obtain ⟨w, hsamePeriod⟩ := fixedCompletion_of_relative_span D A.y V δ A.row_independent hindex
    hcov period hperiod (hspan A.y)
  have hb : (1000 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hbPos : 0 < D.b := by linarith
  have hb4 : (208 : ℝ) ≤ D.b ^ 4 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1000 by norm_num) hb 4
    norm_num at h
    linarith
  have hd := D.m47_actual_positive_row_candidate
  have hdReal : 0 < (D.rowDim : ℝ) := by exact_mod_cast hd
  have hfrac : (104 : ℝ) / D.b ^ 4 ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hn : 0 < A.n := by
    have hpos : 0 < (1 - 104 / D.b ^ 4) * (D.rowDim : ℝ) := mul_pos (by linarith) hdReal
    exact_mod_cast hpos.trans_le hrank
  have hcol : (finrank ℂ D.Column : ℝ) ≤ 2 * D.rowDim := by
    have hsmall : 5 * (D.b ^ 4)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hhalf := mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ 1 - 5 * (D.b ^ 4)⁻¹ by linarith)
      (show 0 ≤ (finrank ℂ D.Column : ℝ) by positivity)
    linarith only [hhalf, D.m47_actual_row_rank_candidate]
  have hused : (A.used.card : ℝ) ≤ t.card := by exact_mod_cast A.used_card_le_original
  have hcostUsed : (A.used.card : ℝ) * finrank ℂ D.Column ≤
      (80 / 19 : ℝ) * D.rowDim * D.logB + finrank ℂ D.Column := by
    simpa [Data.b] using (mul_le_mul_of_nonneg_right hused
      (show 0 ≤ (finrank ℂ D.Column : ℝ) by positivity)).trans hcost
  have hdim : (A.n : ℝ) + w.k = D.rowDim := by exact_mod_cast w.dim_eq.symm
  have hmissing : (w.k : ℝ) * D.b ^ 4 ≤ 104 * D.rowDim := by
    have h : (w.k : ℝ) ≤ 104 / D.b ^ 4 * (D.rowDim : ℝ) :=
      by nlinarith only [hrank, hdim]
    have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ D.b ^ 4 by positivity)
    have hcancel : (104 / D.b ^ 4 * (D.rowDim : ℝ)) * D.b ^ 4 = 104 * D.rowDim := by
      field_simp [hbPos.ne'] <;> ring
    rwa [hcancel] at hmul
  have hB : 0 ≤ D.budget := (Data.HasLogBound.pos D).le
  have hδ : δ ≤ A.used.card * finrank ℂ D.Column * D.budget := by
    have hfactor : 0 ≤ (A.used.card : ℝ) * finrank ℂ D.Column * D.budget := by positivity
    have h := mul_le_mul_of_nonneg_right D.m48_cost_ratio_affordable hfactor
    simpa only [δ, one_mul, mul_assoc] using h
  have hell : (64 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hbound := m49_budget_eleven_half D.b D.logB (finrank ℂ D.Column) D.rowDim
    A.n w.k A.used.card (D.logB * D.budget) D.mainHeight δ D.budget hb hdReal hcol
    hell hB D.le_of_hasLogBound rfl hdim (by positivity) hmissing hcostUsed hδ
    (m49_raw_main_height_abs P D)
  have hnonneg : 0 ≤ (A.n : ℝ) * (D.logB * D.budget) := mul_nonneg (Nat.cast_nonneg _) hB
  have hweak := mul_le_mul_of_nonneg_right (show (23 / 2 : ℝ) ≤ D.logB by linarith) hnonneg
  have hbudget : (2 * (D.rowDim : ℝ) + A.n) * (D.logB * D.budget) + 2 * δ +
      w.k * (D.b ^ 3 / 4 - D.mainHeight) ≤ A.n * (D.logB ^ 2 * D.budget) := by
    nlinarith only [hbound, hweak]
  have hfull : FullDefectCompletion D A.n w.k A.y V δ (D.b ^ 3 / 4) 0 :=
    ⟨w.z, w.θ, m49Gamma D w.period w.θ, w.e, m49Q D w.k, m49G D, m49Lattice D w.θ,
      m49_theta_injective w, w.independent, w.dim_eq, w.fit, (m49_vol_nonzero w).1,
      (m49_vol_nonzero w).2, Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit hd,
      w.prefix_cov, m49_full_covolume w, by simpa using m49_price_quarter w,
      m49_gamma_nonzero w, m49_gamma_height_donor w, w.sum_e, m49_pairing_integral w,
      m49_recombine w⟩
  exact ⟨N, hval, hsharp, period, hperiod, t, A, w, hsamePeriod,
    ⟨hn, w.dim_eq.symm, A.row_independent, hindex, le_rfl, hfull⟩, hbudget⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
