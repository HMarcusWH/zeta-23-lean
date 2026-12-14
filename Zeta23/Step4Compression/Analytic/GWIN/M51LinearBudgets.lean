import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! M51: explicit linear-order scalar budget. All clocks, radii, tail
rates and coefficient-growth rates are fixed in the stated quantifier order.
Candidate source, not a compiler receipt. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Zeta23.Step4Compression.Analytic.GWIN

theorem m51_pow_as_exp (a : ℝ) (ha : 0 < a) (k : ℕ) :
    a ^ k = exp ((k : ℝ) * log a) := by
  rw [Real.exp_nat_mul, Real.exp_log ha]

/-- Fixed linear moment order and right endpoint. The strict positive
slack ζ pays all constant factors, including ceiling errors. -/
theorem m51_linear_budgets (R B α τ ζ : ℝ)
    (hR : 3 < R) (hB : 1 ≤ B) (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hζ : 0 < ζ) :
    ∃ K C : ℝ, 0 < K ∧ 1 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, let k := Nat.ceil (K * T)
        0 ≤ T ∧
        6 * B * exp (α * T) * (3 / R) ^ k ≤ exp (-τ * T) / 4 ∧
        ((2 * B + 1) * exp (α * T)) * exp (4 * T) * (1 / 2 : ℝ) ^ (k + 1) ≤ exp (-τ * T) / 8 ∧
        ((2 * B + 1) * exp (α * T)) * exp (-(C * T)) * (3 : ℝ) ^ (k + 1) ≤ exp (-τ * T) / 8 := by
  have hR0 : 0 < R := by linarith
  have hB0 : 0 ≤ B := by linarith
  let c := log R - log 3
  have hc : 0 < c := sub_pos.mpr (Real.log_lt_log (by norm_num) hR)
  have h2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  let K := max 1 (max ((α + τ + ζ) / c) ((α + τ + 4 + ζ) / log 2))
  let C := α + τ + ζ + 2 * K + 2
  let G := 2 * B + 1
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hG : 0 < G := by dsimp only [G]; linarith
  have hKc : α + τ + ζ ≤ K * c := (div_le_iff₀ hc).mp
    ((le_max_left ((α + τ + ζ) / c) ((α + τ + 4 + ζ) / log 2)).trans (le_max_right _ _))
  have hK2 : α + τ + 4 + ζ ≤ K * log 2 := (div_le_iff₀ h2).mp
    ((le_max_right ((α + τ + ζ) / c) ((α + τ + 4 + ζ) / log 2)).trans (le_max_right _ _))
  refine ⟨K, C, hK0, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (log (24 * G) / ζ)] with T hT hTlog
  let k := Nat.ceil (K * T)
  have hT0 : 0 ≤ T := by linarith
  have hk : K * T ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) < K * T + 1 := Nat.ceil_lt_add_one (mul_nonneg hK0.le hT0)
  have hck : (α + τ + ζ) * T ≤ (k : ℝ) * c := calc
    _ ≤ (K * c) * T := mul_le_mul_of_nonneg_right hKc hT0
    _ = (K * T) * c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk hc.le
  have h2k : (α + τ + 4 + ζ) * T ≤ ((k : ℝ) + 1) * log 2 := calc
    _ ≤ (K * log 2) * T := mul_le_mul_of_nonneg_right hK2 hT0
    _ = (K * T) * log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hk]) h2.le
  have hlog3 : log (3 : ℝ) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h3k : ((k : ℝ) + 1) * log 3 ≤ 2 * (K * T + 2) := calc
    _ ≤ ((k : ℝ) + 1) * 2 := mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ ≤ _ := by linarith only [hk']
  have hlogpay : log (24 * G) ≤ ζ * T := by
    have h := (div_le_iff₀ hζ).mp hTlog
    linarith only [h]
  have hsmall : exp (-ζ * T) ≤ 1 / (24 * G) := calc
    _ ≤ exp (-log (24 * G)) := Real.exp_le_exp.mpr (by linarith only [hlogpay])
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 24 * G), one_div]
  have hpaid := (le_div_iff₀ (by positivity : 0 < 24 * G)).mp hsmall
  have hGpay : G * exp (-ζ * T) ≤ 1 / 24 := by nlinarith only [hpaid]
  have hBpay : 6 * B * exp (-ζ * T) ≤ 1 / 4 := by
    have hBG : B ≤ G := by dsimp only [G]; linarith
    have h := mul_le_mul_of_nonneg_right hBG (exp_nonneg (-ζ * T))
    nlinarith only [hGpay, h]
  have hpow : (3 / R) ^ k = exp (-((k : ℝ) * c)) := by
    rw [m51_pow_as_exp _ (by positivity : 0 < 3 / R), Real.log_div (by norm_num) (by linarith : R ≠ 0)]
    congr 1; dsimp only [c] <;> ring
  have hpow2 : (1 / 2 : ℝ) ^ (k + 1) = exp (-(((k : ℝ) + 1) * log 2)) := by
    rw [m51_pow_as_exp _ (by norm_num : (0 : ℝ) < 1 / 2), Nat.cast_succ,
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    congr 1 <;> ring
  have hpow3 : (3 : ℝ) ^ (k + 1) = exp (((k : ℝ) + 1) * log 3) := by
    rw [m51_pow_as_exp _ (by norm_num : (0 : ℝ) < 3), Nat.cast_succ]
  have hEm : α * T - (k : ℝ) * c ≤ -τ * T - ζ * T := by nlinarith only [hck]
  have hEl : α * T + 4 * T - ((k : ℝ) + 1) * log 2 ≤ -τ * T - ζ * T := by
    nlinarith only [h2k]
  have hEu : α * T - C * T + ((k : ℝ) + 1) * log 3 ≤ -τ * T - ζ * T := by
    dsimp only [C]; nlinarith only [h3k, hT]
  have hsplit : exp (-τ * T - ζ * T) = exp (-ζ * T) * exp (-τ * T) := by
    rw [← Real.exp_add]; congr 1 <;> ring
  have hmean : 6 * B * exp (α * T) * (3 / R) ^ k ≤ exp (-τ * T) / 4 := calc
    _ = (6 * B) * exp (α * T - (k : ℝ) * c) := by rw [hpow, sub_eq_add_neg, Real.exp_add] <;> ring
    _ ≤ (6 * B) * exp (-τ * T - ζ * T) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEm) (by positivity)
    _ = (6 * B * exp (-ζ * T)) * exp (-τ * T) := by rw [hsplit] <;> ring
    _ ≤ (1 / 4 : ℝ) * exp (-τ * T) := mul_le_mul_of_nonneg_right hBpay (exp_nonneg _)
    _ = _ := by ring
  have hleft : (G * exp (α * T)) * exp (4 * T) * (1 / 2 : ℝ) ^ (k + 1) ≤ exp (-τ * T) / 8 := calc
    _ = G * exp (α * T + 4 * T - ((k : ℝ) + 1) * log 2) := by
      rw [hpow2, sub_eq_add_neg, Real.exp_add, Real.exp_add] <;> ring
    _ ≤ G * exp (-τ * T - ζ * T) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEl) hG.le
    _ = (G * exp (-ζ * T)) * exp (-τ * T) := by rw [hsplit] <;> ring
    _ ≤ (1 / 8 : ℝ) * exp (-τ * T) := mul_le_mul_of_nonneg_right (by linarith only [hGpay]) (exp_nonneg _)
    _ = _ := by ring
  have hright : (G * exp (α * T)) * exp (-(C * T)) * (3 : ℝ) ^ (k + 1) ≤ exp (-τ * T) / 8 := calc
    _ = G * exp (α * T - C * T + ((k : ℝ) + 1) * log 3) := by
      rw [hpow3, sub_eq_add_neg, Real.exp_add, Real.exp_add] <;> ring
    _ ≤ G * exp (-τ * T - ζ * T) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEu) hG.le
    _ = (G * exp (-ζ * T)) * exp (-τ * T) := by rw [hsplit] <;> ring
    _ ≤ (1 / 8 : ℝ) * exp (-τ * T) := mul_le_mul_of_nonneg_right (by linarith only [hGpay]) (exp_nonneg _)
    _ = _ := by ring
  exact ⟨hT0, hmean, hleft, hright⟩

end Zeta23.Step4Compression.Analytic.GWIN
