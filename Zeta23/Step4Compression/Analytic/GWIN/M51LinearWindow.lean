import Zeta23.Step4Compression.Analytic.GWIN.M51GammaCore
import Zeta23.Step4Compression.Analytic.GWIN.M51LinearBudgets

/-! Uniform linear-window selection from one fixed moment certificate.
Only the generic core and scalar budgets are imported. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Zeta23.Step4Compression.Analytic.GWIN

/-- The factor 2B+1 is fixed before T and X. -/
theorem m51_growth_envelope (E E' : ℝ → ℝ) (R B α τ T X : ℝ)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hX : 0 ≤ X) (hcap : X ≤ exp (α * T))
    (hE : M51FixedMoments E R B) (hE' : M51FixedMoments E' R B) :
    ∀ v ≥ 0, exp (-τ * T) - (E v - X * E' v) ≤
      ((2 * B + 1) * exp (α * T)) * exp v := by
  have ha : 1 ≤ exp (α * T) := Real.one_le_exp_iff.mpr (mul_nonneg hα hT)
  have h1x : 1 + X ≤ 2 * exp (α * T) := by linarith
  have hcoef := mul_le_mul_of_nonneg_left h1x (show 0 ≤ B by linarith)
  have hG : B * (1 + X) + 1 ≤ (2 * B + 1) * exp (α * T) := by
    nlinarith only [hcoef, ha]
  intro v hv
  have hEv := (abs_le.mp (hE.1 v hv)).1
  have hE'v := (abs_le.mp (hE'.1 v hv)).2
  have hXv := mul_le_mul_of_nonneg_left hE'v hX
  have hqv : exp (-τ * T) ≤ exp v := Real.exp_le_exp.mpr (by
    have h := mul_nonneg hτ hT
    nlinarith only [h, hv])
  have hGv := mul_le_mul_of_nonneg_right hG (exp_nonneg v)
  nlinarith only [hEv, hXv, hqv, hGv]

/-- For any fixed nonnegative coefficient and tail exponent, the entire
family of signed differences has a common linear window. -/
theorem m51_linear_window_of_fixed (E E' : ℝ → ℝ) (R B α τ : ℝ)
    (hR : 3 < R) (hB : 1 ≤ B) (hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (hE : M51FixedMoments E R B) (hE' : M51FixedMoments E' R B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ X ∈ Icc 0 (exp (α * T)),
      ∃ u ∈ Icc T (C * T), E u - X * E' u ≤ exp (-τ * T) := by
  obtain ⟨K, C, hK, hC, hbud⟩ := m51_linear_budgets R B α τ 1 hR hB hα hτ (by norm_num)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbud] with T ht
  let k := Nat.ceil (K * T)
  obtain ⟨hT, hmean, hleft, hright⟩ := ht
  intro X hx
  let H := fun v : ℝ => E v - X * E' v
  let G := (2 * B + 1) * exp (α * T)
  let q := exp (-τ * T)
  obtain ⟨hI, hm⟩ := m51_signed_integral E E' R B X k (by linarith) hx.1 hE hE'
  have ha : 1 ≤ exp (α * T) := Real.one_le_exp_iff.mpr (mul_nonneg hα hT)
  have h1x : 1 + X ≤ 2 * exp (α * T) := by linarith [hx.2]
  have hB0 : 0 ≤ B := by linarith
  have hR0 : 0 < R := by linarith
  have hp : 0 ≤ (3 / R : ℝ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_left h1x (show 0 ≤ 3 * B by positivity)
  have hcmp : 3 * B * (1 + X) * (3 / R) ^ k ≤ 6 * B * exp (α * T) * (3 / R) ^ k := by
    apply mul_le_mul_of_nonneg_right _ hp
    linarith only [hmul]
  have hpaid := hm.trans (mul_le_mul_of_nonneg_left (hcmp.trans hmean)
    (m51_mass_pos k 3 (by norm_num)).le)
  exact m51_window_from_paid_gamma H k T (C * T) q G (exp_pos _) (by dsimp only [G]; positivity)
    (m51_growth_envelope E E' R B α τ T X hB hα hτ hT hx.1 hx.2 hE hE') hI hpaid hleft hright

/-- Recover exactly the historical quadratic window by eventual containment.
No bound on the constant C uniform across polar pairs is needed. -/
theorem m51_quadratic_of_linear (E E' : ℝ → ℝ) (α τ C : ℝ)
    (h : ∀ᶠ T : ℝ in atTop, ∀ X ∈ Icc 0 (exp (α * T)),
      ∃ u ∈ Icc T (C * T), E u - X * E' u ≤ exp (-τ * T)) :
    ∀ᶠ T : ℝ in atTop, ∀ X ∈ Icc 0 (exp (α * T)),
      ∃ u ∈ Icc T (T ^ 2), E u - X * E' u ≤ exp (-τ * T) := by
  filter_upwards [h, eventually_ge_atTop C, eventually_ge_atTop (0 : ℝ)] with T hT hTC hT0
  intro X hx
  obtain ⟨u, hu, hb⟩ := hT X hx
  have hh := mul_le_mul_of_nonneg_right hTC hT0
  exact ⟨u, ⟨hu.1, hu.2.trans (by simpa only [pow_two] using hh)⟩, hb⟩

end Zeta23.Step4Compression.Analytic.GWIN
