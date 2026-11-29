import Zeta23.OPICATerminal.Analytic.Weighted.PrimeErrorSource
import Zeta23Arithmetic.NativePrincipal

/-! Eventual one-sided upper bounds for the compact weighted source. -/
noncomputable section
open Filter Set

namespace Zeta23.OPICATerminal.Weighted

theorem weightedRamp_eventual_upper {d : Nat.Primes} (hd : AllowedPrime d) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1/2) :
    ∀ᶠ x : ℝ in atTop, weightedRamp d x ≤ x^(1/2+t) := by
  have hupper := (Zeta23Arithmetic.Principal.principal_weighted_upper
    (show 1/2 < 1/2+t by linarith) (show 1/2+t < 1 by linarith) d hd).2
  filter_upwards [hupper, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hx0 : 0 < x := by linarith
  calc
    weightedRamp d x ≤ x * x^(1/2+t-1 : ℝ) :=
      mul_le_mul_of_nonneg_left hx hx0.le
    _ = x^(1 : ℝ) * x^(1/2+t-1 : ℝ) := by rw [Real.rpow_one]
    _ = x^(1/2+t) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring

theorem weightedEnergy_eventual_upper {d : Nat.Primes} (hd : AllowedPrime d) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1/2) :
    ∀ᶠ Y : ℝ in atTop, weightedEnergy d Y ≤ Y^(3*t)/(2*t) := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 (weightedRamp_eventual_upper hd ht ht1)
  filter_upwards [eventually_ge_atTop (max B (2 : ℝ))] with Y hY
  have hY2 : 2 ≤ Y := (le_max_right B 2).trans hY
  have hYpos : 0 < Y := by linarith
  have hupper (x : ℝ) (hx : x ∈ Icc Y (Y^(3/2 : ℝ))) :
      weightedRamp d x ≤ 1 * x^(1/2+t) := by
    simpa only [one_mul] using hB x ((le_max_left B 2).trans (hY.trans hx.1))
  calc
    weightedEnergy d Y ≤ ((1 : ℝ)^2/(2*t))*Y^(3*t) :=
      OPICAExtractionR1.window_energy_bound (weightedRamp d) hY2 ht zero_le_one
        (weightedRamp_continuousOn d hYpos) hupper
    _ = Y^(3*t)/(2*t) := by ring

end Zeta23.OPICATerminal.Weighted

