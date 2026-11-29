import Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergyWindow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact energy of a synthetic positive power, validating the natural
energy exponent without making a claim about the weighted arithmetic source. -/

set_option autoImplicit false

noncomputable section

open intervalIntegral Set

namespace Zeta23.OPICATerminal

/-- The positive source `x ↦ x^(1/2 + a)` has an exact closed-form energy. -/
theorem generalPositiveWindowEnergy_power_model {p L a Y : ℝ}
    (hp : 0 < p) (hL : 1 ≤ L) (ha : 0 < a) (hY : 1 ≤ Y) :
    generalPositiveWindowEnergy (fun x => x ^ (1 / 2 + a)) p L Y =
      (Y ^ (p * L * a) - Y ^ (p * a)) / (p * a) := by
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hOrdered : Y ≤ Y ^ L := by
    conv_lhs => rw [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le hY hL
  have hpa : 0 < p * a := mul_pos hp ha
  have hExp : p * a - 1 + 1 = p * a := by ring
  have hNotZero : 0 ∉ uIcc Y (Y ^ L) := by
    rw [uIcc_of_le hOrdered]
    exact fun h => hYpos.not_ge h.1
  calc
    generalPositiveWindowEnergy (fun x => x ^ (1 / 2 + a)) p L Y =
        ∫ x in Y..Y ^ L, x ^ (p * a - 1) := by
      unfold generalPositiveWindowEnergy
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hOrdered] at hx
      have hx0 : 0 < x := hYpos.trans_le hx.1
      rw [general_positive_density_eq_rpow _ p hx0,
        max_eq_left (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
        ← Real.rpow_add hx0]
      congr 1
      ring
    _ = (Y ^ (p * L * a) - Y ^ (p * a)) / (p * a) := by
      rw [integral_rpow (Or.inr ⟨by linarith [hpa], hNotZero⟩), hExp,
        ← Real.rpow_mul hYpos.le, show L * (p * a) = p * L * a by ring]

end Zeta23.OPICATerminal
