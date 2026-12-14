import Zeta23Arithmetic.New.Endgame.PrimeError

/-! Local Euler factors and the principal pole correction are analytic units
in the open critical strip. Consequently the order counted by the centered
prime error is exactly the order of the associated primitive L-function. -/
noncomputable section
open DirichletCharacter Complex Filter Topology

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- On the open right half-plane every removed Euler factor is nonzero. -/
theorem primeEulerFactor_ne_zero {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < (p : ℝ)),
      Complex.neg_re]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (χ.norm_le_one _)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs))
  intro e
  simp only [(sub_eq_zero.mp e).symm, norm_one, lt_self_iff_false] at hnorm

/-- Use the ordinary primitive L-function, including at conductor one. -/
def primeErrorPrimitiveOrder {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℕ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  analyticOrderNatAt χ.primitiveCharacter.LFunction s

/-- Induction of characters preserves the multiplicity throughout the open
right half-plane away from the pole removed in the principal character. -/
theorem order_entireL_eq_primitive {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    analyticOrderNatAt (entireL χ) s = primeErrorPrimitiveOrder χ s := by
  classical
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let F (z : ℂ) := ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-z))
  let G (z : ℂ) := (if χ = 1 then z-1 else 1) * F z
  have hF : AnalyticAt ℂ F s := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards with w
    dsimp [F]
    refine DifferentiableAt.fun_finsetProd fun p hp => ?_
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    fun_prop
  have hF0 : F s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    primeEulerFactor_ne_zero ψ (Nat.prime_of_mem_primeFactors hp) hs
  have hG : AnalyticAt ℂ G s := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp hF] with w hw
    by_cases hχ : χ = 1
    · simp only [G, ite_eq_left hχ]
      fun_prop
    · simpa only [G, ite_eq_right hχ, one_mul] using hw
  have hG0 : G s ≠ 0 := mul_ne_zero (by by_cases hχ : χ = 1 <;> simp [hχ,sub_ne_zero.mpr hs1]) hF0
  have hψ : AnalyticAt ℂ ψ.LFunction s := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact differentiableAt_LFunction ψ z (.inl hz)
  have he : entireL χ =ᶠ[𝓝 s] (ψ.LFunction * G) := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    have hc : χ.LFunction z = ψ.LFunction z * F z := by
      simpa only [ψ, F, changeLevel_primitiveCharacter] using
        (LFunction_changeLevel χ.conductor_dvd_level ψ (.inr hz))
    have hr : entireL χ z = (if χ = 1 then z-1 else 1) * χ.LFunction z := by
      by_cases hχ : χ = 1
      · subst χ
        simp only [entireL, ite_true, LFunctionTrivChar₁, Function.update_of_ne hz]
      · simp [entireL, hχ]
    rw [hr, hc]
    simp only [Pi.mul_apply, G]
    ring
  change (analyticOrderAt (entireL χ) s).toNat = (analyticOrderAt ψ.LFunction s).toNat
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hψ hG, hG.analyticOrderAt_eq_zero.mpr hG0, add_zero]

/-- The nonvanishing interface of OpenAI's result family 003. The theorem
published on that development's own mathlib revision has this statement. -/
def SevenEighthsNonvanishing : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7/8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0

/-- Reflect a primitive zero into a zero of the inverse character. Applying
the functional equation for the inverse also covers conductor one. -/
theorem inverse_primitive_zero_one_sub {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hprim : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    (hzero : χ.LFunction s = 0) : (χ⁻¹).LFunction (1-s) = 0 := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  have hn' : 1-s ≠ 0 := by
    intro h
    have := congrArg Complex.re (sub_eq_zero.mp h)
    simp only [Complex.one_re] at this
    linarith
  have hγ : gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · simpa only [he.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos hs
    · have hpos : 0 < (s+1).re := by simp only [Complex.add_re,Complex.one_re]; linarith
      simpa only [ho.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos hpos
  have hc : completedLFunction χ s = 0 := by
    have hh := LFunction_eq_completed_div_gammaFactor χ s (.inl hn)
    rw [hzero] at hh
    exact (div_eq_zero_iff.mp hh.symm).resolve_right hγ
  have hi : (χ⁻¹).IsPrimitive := by
    change (χ⁻¹).conductor = N
    exact χ.conductor_inv.trans hprim
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl hn'), hi.completedLFunction_one_sub,
    inv_inv, hc, mul_zero, zero_div]

/-- Every positive analytic order of the actual character function in the
open strip gives a primitive zero inside both closed 7/8 edges. -/
theorem primeError_character_order_strip (hNV : SevenEighthsNonvanishing)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s.re < 1) (k : Fin (analyticOrderNatAt (entireL χ) s)) :
    1/8 ≤ s.re ∧ s.re ≤ 7/8 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hne : s ≠ 1 := by intro h; simp [h] at hs1
  have hz : ψ.LFunction s = 0 := by
    by_contra hn
    have hzero : primeErrorPrimitiveOrder χ s = 0 := by
      change (analyticOrderAt ψ.LFunction s).toNat = 0
      rw [analyticOrderAt_eq_zero.mpr (.inr hn)]
      rfl
    have ho := (order_entireL_eq_primitive χ hs hne).trans hzero
    exact (Nat.not_lt_zero k.1) (ho ▸ k.isLt)
  constructor
  · by_contra! h
    have hp : (7/8 : ℝ) < (1-s).re := by simp only [Complex.sub_re,Complex.one_re]; linarith
    have np : ¬ (ψ⁻¹ = 1 ∧ 1-s = 1) := by
      rintro ⟨_,hh⟩
      have := congrArg Complex.re hh
      simp only [Complex.sub_re,Complex.one_re] at this
      linarith
    exact hNV ψ⁻¹ hp np (inverse_primitive_zero_one_sub ψ χ.primitiveCharacter_isPrimitive hs hs1 hz)
  · by_contra! h
    exact hNV ψ h (fun hh => hne hh.2) hz

end Zeta23Arithmetic.Research.Step4Compression.Continuation
