module

public import Zeta23.Step4Compression.Analytic.Perron.GapPartialFractions

/-! Logarithmic growth is stable under the finite signed character average. -/
public section
noncomputable section
open Real Complex Finset
namespace Zeta23.Step4Compression.Analytic.Perron

theorem one_le_log_abs_add_three {t : ℝ} (ht : 6≤|t|) : 1≤Real.log (|t|+3) := by
  have hn := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(3:ℝ)⁻¹)
  rw [Real.log_inv] at hn
  have h := Real.log_le_log (by norm_num : (0:ℝ)<3*3) (show (3:ℝ)*3≤|t|+3 by linarith)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith

/-- Absorb the fixed conductor into the implied constant. -/
theorem fixed_log_le {Q t : ℝ} (hQ : 1≤Q) (ht : 6≤|t|) :
    Real.log (Q*(|t|+3)) ≤ (Real.log Q+1)*Real.log (|t|+3) := by
  have hp : 0<Q := by linarith
  have hL := one_le_log_abs_add_three ht
  rw [Real.log_mul hp.ne' (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hL (Real.log_nonneg hQ)]

/-- Use a single constant for all heights and all real parts in the strip. -/
theorem finite_strip_growth_on {a b : ℝ} {ι : Type*} [Fintype ι] (f g : ι → ℂ → ℂ)
    (Q R : ℝ) (hQ : 1≤Q) (hR : 1≤R) (w : ℂ)
    (hf : ∀ i, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 6≤|s.im| → a≤s.re → s.re≤b →
      ‖f i s‖ ≤ C*Real.log (Q*(|s.im|+3)))
    (hg : ∀ i, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 6≤|s.im| → a≤s.re → s.re≤b →
      ‖g i s‖ ≤ C*Real.log (R*(|s.im|+3))) :
    ∃ C : ℝ, 0≤C ∧ ∀ s : ℂ, 6≤|s.im| → a≤s.re → s.re≤b →
      ‖(∑ i, (f i s-g i s))/w‖ ≤ C*Real.log (|s.im|+3) := by
  classical
  choose A hA hAf using hf
  choose B hB hBg using hg
  let c (i : ι) := A i*(Real.log Q+1)+B i*(Real.log R+1)
  have hc (i : ι) : 0≤c i := by
    dsimp [c]; have := hA i; have := hB i
    have := Real.log_nonneg hQ; have := Real.log_nonneg hR; positivity
  refine ⟨(∑ i, c i)/‖w‖, div_nonneg (Finset.sum_nonneg fun i _ => hc i) (norm_nonneg _),
    fun s ht hlo hhi => ?_⟩
  have point (i : ι) : ‖f i s-g i s‖ ≤ c i*Real.log (|s.im|+3) := by
    have f' := (hAf i s ht hlo hhi).trans (mul_le_mul_of_nonneg_left (fixed_log_le hQ ht) (hA i).le)
    have g' := (hBg i s ht hlo hhi).trans (mul_le_mul_of_nonneg_left (fixed_log_le hR ht) (hB i).le)
    apply (norm_sub_le _ _).trans
    dsimp [c]; linarith only [f',g']
  rw [norm_div,div_mul_eq_mul_div,Finset.sum_mul]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => point i)) (norm_nonneg _)

/-- The upper zero-free strip used for the deterministic selector. -/
theorem finite_strip_growth {ι : Type*} [Fintype ι] (f g : ι → ℂ → ℂ)
    (Q R : ℝ) (hQ : 1≤Q) (hR : 1≤R) (w : ℂ)
    (hf : ∀ i, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 6≤|s.im| → 43/48≤s.re → s.re≤2 →
      ‖f i s‖ ≤ C*Real.log (Q*(|s.im|+3)))
    (hg : ∀ i, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 6≤|s.im| → 43/48≤s.re → s.re≤2 →
      ‖g i s‖ ≤ C*Real.log (R*(|s.im|+3))) :
    ∃ C : ℝ, 0≤C ∧ ∀ s : ℂ, 6≤|s.im| → 43/48≤s.re → s.re≤2 →
      ‖(∑ i, (f i s-g i s))/w‖ ≤ C*Real.log (|s.im|+3) :=
  finite_strip_growth_on f g Q R hQ hR w hf hg

end Zeta23.Step4Compression.Analytic.Perron
