import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance

/-!
R3-04 S4: common rational scale credit and the residual uniform-clearance
price after spending that credit.

The Archimedean comparison and rational-scale construction adapt the
retained arithmetic of Levent Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
The credit cap uses the literal floor/ceiling exponents and the retained
sum of allowed losses; it never invokes the old marked index supplier.

The served-prime conclusions bound the sufficient uniform-clearance
formula after an integral rescaling affordable from this exact credit.
They do not bound the optimum determinant of the actual physical lattice,
and they do not refute an existential common-scale M48Normalization.

Independent literal expectations were committed before this candidate.
Candidate source only until exact-source qualification is completed.
-/

noncomputable section
open Finset Module Parameters Real Submodule LevelPlaces.LevelForm LinearMap
open scoped BigOperators Classical

namespace Data
variable {P : Parameters} (D : Data P)

/-- The retained Archimedean proof keeps the entire logarithmic scale
credit, with the original integral generating set and all embeddings.
The credit can be any real number; using the original norm cap additionally
requires that it be nonnegative. No local index is asserted here. -/
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hybrid_short_norm_with_credit (q : ℚ) (q0 : 0 < q) (C : ℝ)
    (e : log q + C ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      (D.retainedScaleExponent l : ℝ) * log l) :
    ∃ S ⊆ D.integralRamified, span ℂ S = ⊤ ∧
      ∀ φ ∈ S, ∀ s (σ : ℂ ≃+* ℂ),
        (D.Θ 1 (((q : ℂ) • D.projectedPoincare s) φ)).normSqAt σ ≤
          exp (D.mainHeight - D.m * D.remainder + D.logB * D.budget - 2 * C) := by
  have el := (le_sub_iff_add_le).mpr e
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨_, ?_, D.span_short_ramifiedColumns, ?_⟩
  · intro φ k l _ _
    exact ⟨φ.1.2, k.1 l⟩
  · intro φ k s σ
    unfold retainedScaleExponent at el
    exact (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
      (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + D.budget)
      (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
        grw [el, heightPerRow_le, Int.floor_le]
        simp [sub_mul, -mem_filter, -union_singleton]
        grw [sum_allowedLoss_mul_log_le]; ring; simpa using D.le_of_hasLogBound)

/-- Fix one rational scale before translates, finite caller families,
places, and twists. The ordinary logarithm is retained as an equality,
so all the saved exponent mass is available for an explicit comparison. -/
theorem exists_hybrid_rational_scale_exact :
    ∃ q > (0 : ℚ),
      log q = ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        (D.hybridScaleExponent l : ℝ) * log l ∧
      ∀ l [Fact l.Prime],
        ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l := by
  exact exists_rat_log_eq_and_padic_norm_eq
    (D.nonsplitPrimes ∪ {D.N}) D.hybridScaleExponent
    (by grind [N_prime, nonsplitPrimes]) (by
      intro p hp
      have hs : p ∉ D.nonsplitPrimes :=
        fun h => hp (Finset.mem_union.mpr (Or.inl h))
      have hn : p ≠ D.N := by intro h; subst p; simp at hp
      have hno : ¬ D.isUnmarkedScalePrime p := fun h => hs h.1
      simp [hybridScaleExponent, hno, retainedScaleExponent, allowedLoss, hs, hn])

/-- All the actual exponent savings, not only the saving at d, fit within
two thirds of the original scalar budget. At an eligible prime the
floor-minus-ceiling gap is at most 2 loss minus m times the collision sum;
at an ineligible prime it is zero. In particular the separately treated
level prime contributes no credit. -/
theorem m48_hybrid_scale_credit_bounds :
    0 ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l ∧
    log P.d ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l ∧
    (∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l) ≤
        (2 / 3 : ℝ) * D.budget := by
  let U := D.nonsplitPrimes ∪ {D.N}
  let R : ℝ := ∑ l ∈ U,
    ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l
  have nonneg (l : ℕ) :
      0 ≤ ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast D.hybridScaleExponent_le l))
      (Real.log_natCast_nonneg l)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun l _ => nonneg l
  have hd : P.d ∈ U := Finset.mem_union.mpr (Or.inl D.ramified_mem_nonsplit_scale)
  have hsingle := Finset.single_le_sum (s := U) (fun l _ => nonneg l) hd
  have he : (D.hybridScaleExponent P.d : ℝ) + 1 ≤ D.retainedScaleExponent P.d := by
    exact_mod_cast D.hybridScaleExponent_ramified_add_one_le
  have he' := mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg P.d)
  have hterm : log P.d ≤
      ((D.retainedScaleExponent P.d : ℝ) - D.hybridScaleExponent P.d) * log P.d := by
    nlinarith only [he']
  have hRlow : log P.d ≤ R := hterm.trans hsingle
  have loss_nonneg (l : ℕ) : 0 ≤ D.loss l := by
    unfold Data.loss
    split_ifs <;> positivity
  have allowed_nonneg (l : ℕ) : 0 ≤ D.allowedLoss l := by
    unfold allowedLoss
    split_ifs
    · exact mul_nonneg (by norm_num) (loss_nonneg l)
    · positivity
    · exact le_rfl
  have term_bound (l : ℕ) :
      3 * (((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l) ≤
        2 * (D.allowedLoss l * log l) := by
    by_cases h : D.isUnmarkedScalePrime l
    · have hcollision : 0 ≤ (D.m : ℝ) * D.collisionSum l ∅ := by
        unfold collisionSum
        positivity
      have hfloor : (D.retainedScaleExponent l : ℝ) ≤ 3 * D.loss l - D.gain l := by
        simpa only [retainedScaleExponent, allowedLoss, if_pos h.1] using
          (Int.floor_le (3 * D.loss l - D.gain l))
      have hceil : (D.m : ℝ) * D.collisionSum l ∅ + D.loss l - D.gain l ≤
          (D.hybridScaleExponent l : ℝ) := by
        simpa only [hybridScaleExponent, if_pos h, unmarkedScaleExponent] using
          (Int.le_ceil ((D.m : ℝ) * D.collisionSum l ∅ + D.loss l - D.gain l))
      have hgap : (D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l ≤
          2 * D.loss l := by
        linarith only [hfloor, hceil, hcollision]
      have hweighted := mul_le_mul_of_nonneg_right hgap (Real.log_natCast_nonneg l)
      rw [allowedLoss, if_pos h.1]
      nlinarith only [hweighted]
    · simp only [hybridScaleExponent, if_neg h, sub_self, zero_mul, mul_zero]
      exact mul_nonneg (by norm_num)
        (mul_nonneg (allowed_nonneg l) (Real.log_natCast_nonneg l))
  have hcap : 3 * R ≤ 2 * D.budget := calc
    _ = ∑ l ∈ U,
        3 * (((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l) := by
      simp only [R, Finset.mul_sum]
    _ ≤ ∑ l ∈ U, 2 * (D.allowedLoss l * log l) :=
      Finset.sum_le_sum fun l _ => term_bound l
    _ = 2 * ∑ l ∈ U, D.allowedLoss l * log l := by rw [Finset.mul_sum]
    _ ≤ 2 * D.budget :=
      mul_le_mul_of_nonneg_left (D.sum_allowedLoss_mul_log_le U) (by norm_num)
  change 0 ≤ R ∧ log P.d ≤ R ∧ R ≤ (2 / 3 : ℝ) * D.budget
  exact ⟨hR0, hRlow, by linarith only [hcap]⟩

end Data

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Even spending the entire hybrid exponent credit at the displayed
served prime leaves this sufficient uniform clearing price extremely large.
The subtraction is natural-number subtraction and so also includes u ≥ h;
the conclusion rules out that case under the affordability premise. -/
theorem m48_served_affordable_rescaling_clearance
    (D : Data m48ServedParameters) (u : ℕ)
    (hu : (u : ℝ) * log (535919 : ℝ) ≤
      ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l) :
    (D.logB ^ 41 - (5 / 3 : ℝ)) * D.budget <
      ((D.m48ProjectedClearance 535919 - u : ℕ) : ℝ) * log (535919 : ℝ) := by
  have hcredit := (D.m48_hybrid_scale_credit_bounds).2.2
  have hup : (u : ℝ) * log (535919 : ℝ) ≤ (2 / 3 : ℝ) * D.budget :=
    hu.trans hcredit
  have hl : (1 : ℝ) ≤ log (535919 : ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_three.le.trans (by norm_num))
  have hc := m48_served_clearance_lower D
  have hh : (D.m48ProjectedClearance 535919 : ℝ) ≤
      (D.m48ProjectedClearance 535919 : ℝ) * log (535919 : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hl
  have hnat : D.m48ProjectedClearance 535919 ≤
      u + (D.m48ProjectedClearance 535919 - u) := by omega
  have hreal : (D.m48ProjectedClearance 535919 : ℝ) ≤
      (u : ℝ) + ((D.m48ProjectedClearance 535919 - u : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hmul := mul_le_mul_of_nonneg_right hreal (le_trans (by norm_num : (0 : ℝ) ≤ 1) hl)
  nlinarith only [hc, hh, hup, hmul]

/-- A positive integer multiplier c increases the common rational scale by
log c. Any p^u dividing c costs at least u log p. Consequently an integer
rescaling affordable from all the actual hybrid savings cannot remove the
large residual sufficient uniform-clearance price at the served fixture. -/
theorem m48_served_integer_rescaling_clearance
    (D : Data m48ServedParameters) (c u : ℕ)
    (hc : 0 < c) (hdiv : 535919 ^ u ∣ c)
    (hcredit : log (c : ℝ) ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l) :
    (D.logB ^ 41 - (5 / 3 : ℝ)) * D.budget <
      ((D.m48ProjectedClearance 535919 - u : ℕ) : ℝ) * log (535919 : ℝ) := by
  have hpow : 535919 ^ u ≤ c := Nat.le_of_dvd hc hdiv
  have hpow_real : (535919 : ℝ) ^ u ≤ (c : ℝ) := by exact_mod_cast hpow
  have hlog : (u : ℝ) * log (535919 : ℝ) ≤ log (c : ℝ) := calc
    _ = log ((535919 : ℝ) ^ u) := (Real.log_pow _ _).symm
    _ ≤ _ := Real.log_le_log (by positivity) hpow_real
  exact m48_served_affordable_rescaling_clearance D u (hlog.trans hcredit)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
