import Zeta23.Step4Compression.Common.ValuationQuotientPivotsCompatibility
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ProjectedRank
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedObstruction

/-! Local denominators on the actual projected rows at the hybrid rational
scale. The input gauge is the unmarked collision estimate of Alpöge / Claude /
Anthropic. At a served prime it gives an explicit annihilator of the projected
quotient. The determinant cost still depends on the number of generators of
that quotient. -/

noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical

namespace Data
variable {P : Parameters} (D : Data P)

/-- Local clearing exponent. The ordinary rational scale of the row family
remains fixed as the local integral submodule varies with the prime. -/
def m48ProjectedClearance (p : ℕ) : ℕ :=
  (D.unmarkedScaleExponent p - D.hybridScaleExponent p).toNat

theorem hybrid_add_projected_clearance {p : ℕ} (hp : p ∈ D.nonsplitPrimes) :
    D.hybridScaleExponent p + (D.m48ProjectedClearance p : ℤ) = D.unmarkedScaleExponent p := by
  have he : D.hybridScaleExponent p ≤ D.unmarkedScaleExponent p := by
    by_cases h : D.isUnmarkedScalePrime p
    · unfold hybridScaleExponent
      rw [if_pos h]
    · have hlt : D.retainedScaleExponent p < D.unmarkedScaleExponent p :=
        lt_of_not_ge (fun e => h ⟨hp, e⟩)
      unfold hybridScaleExponent
      rw [if_neg h]
      exact hlt.le
  unfold m48ProjectedClearance
  omega

/-- Each physical translate of an integral ramified column has denominator
dividing the displayed prime power at every allowed twist and place. This
also applies to served primes where the identity gives no budget. -/
theorem m48_clear_projected_row {p : ℕ} [hp : Fact p.Prime] (ι : PadicPlace p)
    (hsmall : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (s : D.G)
    {φ : D.ramifiedColumns} (hφ : φ ∈ D.integralRamified) :
    D.Θ ϑ ((p : embValRing) ^ D.m48ProjectedClearance p • (((q : ℂ) • D.projectedPoincare s) φ))
      ∈ integralForms ι := by
  let h := D.m48ProjectedClearance p
  have he : D.hybridScaleExponent p + (h : ℤ) = D.unmarkedScaleExponent p :=
    D.hybrid_add_projected_clearance hsmall
  have hn : ‖(p : ℂ_[p])‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hv : ‖((q * (p : ℚ)^h : ℚ) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.unmarkedScaleExponent p := by
    rw [← he, zpow_add₀ hn, zpow_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, vq]
  have hi := D.projected_integral_of_unmarked_scale ι (D.isSmallNonsplit_of_mem_scale hsmall) hv ϑ hQ s hφ
  change D.Θ ϑ ((((p : embValRing)^h : embValRing) : ℂ) • ((q : ℂ) • D.projectedPoincare s φ))
    ∈ integralForms ι
  simpa [LinearMap.smul_apply, smul_smul, mul_comm, mul_assoc, mul_left_comm] using hi

/-- On the integral span of the actual selected translates this same prime
power clears every row, irrespective of how many terms are used. -/
theorem m48_clear_projected_span {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hsmall : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G) :
    ∀ x ∈ span embValRing (Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified),
      D.Θ ϑ ((p : embValRing)^D.m48ProjectedClearance p • x) ∈ integralForms ι := by
  let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
  let b := (p : embValRing)^D.m48ProjectedClearance p
  apply show span embValRing _ ≤ N.comap (b • LinearMap.id) from ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨s, _, φ, hφ, rfl⟩
  exact D.m48_clear_projected_row ι hsmall vq ϑ hQ s hφ

/-- The diagonal clearing matrix gives a concrete local determinant for each
physical family, with no hypothesis about linear independence or generators. -/
theorem m48_projected_family_matrix {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hsmall : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ A : Matrix (Fin n) (Fin n) embValRing,
      A.det = (p : embValRing)^(D.m48ProjectedClearance p * n) ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • y j) ∈ integralForms ι := by
  let b := (p : embValRing)^D.m48ProjectedClearance p
  refine ⟨Matrix.diagonal (fun _ => b), by simp [Matrix.det_diagonal, b, pow_mul], ?_⟩
  intro i
  have e : (∑ j, Matrix.diagonal (fun _ : Fin n => b) i j • y j) = b • y i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.diagonal_apply_ne _ hj.symm]
    · simp
  rw [e]
  exact D.m48_clear_projected_span ι hsmall vq ϑ hQ t _ (Submodule.subset_span (hy i))

/-- Given generators in the physical row span for the quotient modulo integral
rows, the actual index divisor now follows without any further hypothesis
about the heights of those generators. The generator count is for the joint
translate set, so this estimate charges no extra translate factor. -/
theorem m48_projected_index_of_rank {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hsmall : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G)
    (r : ℕ) (g : (Fin r → embValRing) →ₗ[embValRing] D.rows) :
    let M := span embValRing (Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified)
    let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    M ≤ (⊤ : Submodule embValRing _).map g ⊔ N →
    (∀ j, g (Pi.basisFun embValRing (Fin r) j) ∈ M) →
    IndexDvd M N ((p : embValRing)^(D.m48ProjectedClearance p * r)) := by
  intro M N hgen hrow
  exact Zeta23Arithmetic.Research.Step4Compression.Continuation.projected_index_dvd_of_generators
    M N (p : embValRing) r (D.m48ProjectedClearance p) g hgen
    (fun j => D.m48_clear_projected_span ι hsmall vq ϑ hQ t _ (hrow j))

/-- A tested local exponent need only be verified when it improves the
universal clearance. Summing the cheaper price for each generator permits a
few expensive directions and many integral or partially integral directions
on the same physical family of translates. -/
theorem m48_projected_index_of_tested_exponents {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hsmall : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G)
    {r : ℕ} (g : (Fin r → embValRing) →ₗ[embValRing] D.rows) (v : Fin r → ℕ) :
    let M := span embValRing (Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified)
    let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    M ≤ (⊤ : Submodule embValRing _).map g ⊔ N →
    (∀ j, g (Pi.basisFun embValRing (Fin r) j) ∈ M) →
    (∀ j, v j < D.m48ProjectedClearance p →
      D.Θ ϑ ((p : embValRing)^(v j) • g (Pi.basisFun embValRing (Fin r) j)) ∈ integralForms ι) →
    IndexDvd M N ((p : embValRing)^(∑ j, min (v j) (D.m48ProjectedClearance p))) := by
  intro M N hgen hrow htest
  apply Zeta23Arithmetic.Research.Step4Compression.Continuation.projected_index_dvd_of_generator_exponents
    M N (p : embValRing) (fun j => min (v j) (D.m48ProjectedClearance p)) g hgen
  intro j
  by_cases hj : v j < D.m48ProjectedClearance p
  · rw [min_eq_left hj.le]
    exact htest j hj
  · rw [min_eq_right (le_of_not_gt hj)]
    exact D.m48_clear_projected_span ι hsmall vq ϑ hQ t _ (hrow j)

/-- For every actual family, remove generators redundant modulo the integral
rows, including relations between field-independent rows. The determinant
exponent charges only the remaining pivots. A finer clearance on one pivot
can be used without changing the others. The family and scale stay fixed
before the local place, multifold twist, and pivot selection. -/
theorem m48_projected_family_pivots {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ J : Finset (Fin n), (∀ i ∈ J, D.Θ ϑ (y i) ∉ integralForms ι) ∧
      LinearIndependent ℂ (fun j : J => y j) ∧
      ∀ v : J → ℕ, (∀ j, v j < D.m48ProjectedClearance p →
        D.Θ ϑ ((p : embValRing)^(v j) • y j) ∈ integralForms ι) →
      ∃ A : Matrix (Fin n) (Fin n) embValRing,
        A.det = (p : embValRing)^(∑ j, min (v j) (D.m48ProjectedClearance p)) ∧
        ∀ i, D.Θ ϑ (∑ j, A i j • y j) ∈ integralForms ι := by
  let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
  let w := (NormedField.valuation (K := ℂ_[p])).comap ιₚ
  have hn (a : ℂ) (ha : a ≠ 0) : w 0 < w a := by
    rw [map_zero, w.pos_iff]
    exact ha
  have hd (a b : ℂ) (hb : b ≠ 0) (hle : w a ≤ w b) : a / b ∈ w.valuationSubring := by
    rw [w.mem_valuationSubring_iff, map_div₀, div_le_one₀ (w.pos_iff.mpr hb)]
    exact hle
  obtain ⟨J, hJ, hli, _hirredundant, mat⟩ :=
    Zeta23.Step4Compression.Common.exists_quotient_pivot_matrix
      w.valuationSubring.toSubring w hn hd y N
  refine ⟨J, hJ, hli, fun v htest => ?_⟩
  let b (j : J) : embValRing := (p : embValRing)^(min (v j) (D.m48ProjectedClearance p))
  have clear (j : J) : b j • y j ∈ N := by
    change D.Θ ϑ (b j • y j) ∈ integralForms ι
    by_cases hj : v j < D.m48ProjectedClearance p
    · simpa only [b, min_eq_left hj.le] using htest j hj
    · obtain ⟨s, _, φ, hφ, he⟩ := hy j
      rw [← he]
      simpa only [b, min_eq_right (le_of_not_gt hj)] using
        D.m48_clear_projected_row ι hp vq ϑ hQ s hφ
  obtain ⟨A, hdet, hrows⟩ := mat b clear
  exact ⟨A, by simpa only [b, Finset.prod_pow_eq_pow_sum] using hdet, hrows⟩

/-- Uniform clearance costs at most one factor per complex row dimension.
The clearing matrix still acts on the entire caller-supplied family. -/
theorem m48_projected_family_rank_matrix {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ r ≤ D.rowDim, ∃ A : Matrix (Fin n) (Fin n) embValRing,
      A.det = (p : embValRing)^(D.m48ProjectedClearance p * r) ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • y j) ∈ integralForms ι := by
  obtain ⟨J, _, hli, mat⟩ := D.m48_projected_family_pivots ι hp vq ϑ hQ t y hy
  obtain ⟨A, hd, hc⟩ := mat (fun _ => D.m48ProjectedClearance p)
    (fun _ h => (lt_irrefl _ h).elim)
  exact ⟨J.card, by simpa using hli.fintype_card_le_finrank, A,
    by simpa [Nat.mul_comm] using hd, hc⟩

end Data

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- At the explicit served prime the uniform annihilator is very expensive.
This is a lower bound on the proved clearing exponent, not on the minimum
local denominator of any individual row. -/
theorem m48_served_clearance_lower (D : Data m48ServedParameters) :
    (D.logB ^ 41 - 1) * D.budget < (D.m48ProjectedClearance 535919 : ℝ) := by
  have hp := (m48_served_example D).1
  have hc := m48_served_scalar_collision_over_budget_pow_forty_one D
  have hallowed := D.sum_allowedLoss_mul_log_le {535919}
  simp only [Finset.sum_singleton] at hallowed
  rw [Data.allowedLoss, if_pos hp] at hallowed
  haveI : Fact (Nat.Prime 535919) := ⟨(Finset.mem_filter.mp hp).2.1⟩
  have hL : 0 ≤ D.loss 535919 := (by positivity : 0 ≤
    D.f * D.logB ^ 2 * (D.a / (535919 : ℝ))).trans (D.le_loss 535919)
  have hl : 1 ≤ Real.log 535919 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (Real.exp_one_lt_three.le.trans (by norm_num))
  have hs := le_mul_of_one_le_right (show 0 ≤ 3 * D.loss 535919 by positivity) hl
  have he : (D.hybridScaleExponent 535919 : ℝ) + (D.m48ProjectedClearance 535919 : ℝ) =
      (D.unmarkedScaleExponent 535919 : ℝ) := by exact_mod_cast D.hybrid_add_projected_clearance hp
  have floor' : (D.hybridScaleExponent 535919 : ℝ) ≤ 3 * D.loss 535919 - D.gain 535919 := by
    have hr : (D.hybridScaleExponent 535919 : ℝ) ≤ (D.retainedScaleExponent 535919 : ℝ) := by
      exact_mod_cast D.hybridScaleExponent_le 535919
    exact hr.trans (by simpa only [Data.retainedScaleExponent, Data.allowedLoss, if_pos hp] using
      (Int.floor_le (3 * D.loss 535919 - D.gain 535919)))
  have ceil' := Int.le_ceil ((D.m : ℝ) * D.collisionSum 535919 ∅ + D.loss 535919 - D.gain 535919)
  change _ ≤ (D.unmarkedScaleExponent 535919 : ℝ) at ceil'
  have h3 : 3 * D.loss 535919 ≤ D.budget := hs.trans hallowed
  have h2 : 2 * D.loss 535919 ≤ D.budget := by linarith only [hL, h3]
  calc
    _ = D.logB ^ 41 * D.budget - D.budget := by ring
    _ < (D.m : ℝ) * D.collisionSum 535919 ∅ - D.budget := sub_lt_sub_right hc _
    _ ≤ (D.m : ℝ) * D.collisionSum 535919 ∅ - 2 * D.loss 535919 := sub_le_sub_left h2 _
    _ ≤ _ := by linarith only [he, floor', ceil']

/-- For a determinant certificate pricing all r generators at the universal
clearing exponent, the fraction of directions it can charge at the example
prime is strictly less than 1 / (logB^41 - 1). Finer generator valuations
could also lower the determinant price. -/
theorem m48_served_rank_budget_necessary (D : Data m48ServedParameters)
    (r C : ℕ) (hr : 0 < r)
    (hcost : (D.m48ProjectedClearance 535919 : ℝ) * r ≤ (C : ℝ) * D.allowedLoss 535919) :
    (D.logB ^ 41 - 1) * r < C := by
  have hb : 0 < D.budget := Data.HasLogBound.pos D
  have hp := (m48_served_example D).1
  have hs := D.sum_allowedLoss_mul_log_le {535919}
  simp only [Finset.sum_singleton] at hs
  haveI : Fact (Nat.Prime 535919) := ⟨(Finset.mem_filter.mp hp).2.1⟩
  have hL : 0 ≤ D.loss 535919 := (by positivity : 0 ≤
    D.f * D.logB ^ 2 * (D.a / (535919 : ℝ))).trans (D.le_loss 535919)
  have hnon : 0 ≤ D.allowedLoss 535919 := by
    rw [Data.allowedLoss, if_pos hp]
    positivity
  have hl : 1 ≤ Real.log 535919 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (Real.exp_one_lt_three.le.trans (by norm_num))
  have ha := (le_mul_of_one_le_right hnon hl).trans hs
  have h := (mul_lt_mul_of_pos_right (m48_served_clearance_lower D) (Nat.cast_pos.mpr hr)).trans_le
    (hcost.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg C)))
  apply (mul_lt_mul_iff_of_pos_right hb).mp
  convert h using 1 <;> ring

/-- For the served-prime example the worst-case price obtained by taking
one uniformly cleared pivot per row dimension strictly exceeds even the
whole selected-prefix budget. This compares two upper-bound formulas and
does not lower-bound the local index of the actual rows. -/
theorem m48_served_uniform_rowdim_over_selected_budget (D : Data m48ServedParameters)
    (hr : 0 < D.rowDim) :
    5 * (D.rowDim : ℝ) * Real.log (1 + D.b^2) * D.budget <
      (D.rowDim : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) := by
  have hb : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hL : (64 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hB : 0 < D.budget := Data.HasLogBound.pos D
  have hcub : 1 + D.b^2 ≤ D.b^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg D.b), sq_nonneg (D.b - 1)]
  have hlog : Real.log (1 + D.b^2) ≤ 3 * D.logB := by
    calc
      _ ≤ Real.log (D.b^3) := Real.log_le_log (by positivity) hcub
      _ = _ := by simp [Real.log_pow, Data.b]
  have hpow : D.logB^2 ≤ D.logB^41 :=
    pow_le_pow_right₀ (by linarith : 1 ≤ D.logB) (by decide)
  have hgap : 5 * Real.log (1 + D.b^2) < D.logB^41 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0 ≤ D.logB)]
  have hprice := (mul_lt_mul_of_pos_right hgap hB).trans (m48_served_clearance_lower D)
  calc
    _ = (D.rowDim : ℝ) * (5 * Real.log (1 + D.b^2) * D.budget) := by ring
    _ < (D.rowDim : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) :=
      mul_lt_mul_of_pos_left hprice (Nat.cast_pos.mpr hr)

/-- The same negative control with the actual logarithmic determinant
price. The factor log p is part of the price, rather than a new lower
bound on the optimum index of the selected rows. -/
theorem m48_served_uniform_logprice_over_selected_budget (D : Data m48ServedParameters)
    (hr : 0 < D.rowDim) :
    5 * (D.rowDim : ℝ) * Real.log (1 + D.b^2) * D.budget <
      (D.rowDim : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ) := by
  have hl : (1 : ℝ) ≤ Real.log (535919 : ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_three.le.trans (by norm_num))
  exact (m48_served_uniform_rowdim_over_selected_budget D hr).trans_le
    (le_mul_of_one_le_right (by positivity) hl)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
