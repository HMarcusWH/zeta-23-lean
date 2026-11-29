import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
import Zeta23.OPICATerminal.Analytic.Weighted.WeightedArithmeticUpper
import Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergySharpness

/-! Upper transport for the weighted energy with real moment and window exponents. -/

noncomputable section

open Filter Set intervalIntegral

namespace Zeta23.OPICATerminal.Weighted

/-- A coefficient-one pointwise upper bound supplies the exact power-window energy upper. -/
theorem general_positive_energy_le_of_pointwise_upper {f : ℝ → ℝ} {p L t Y : ℝ}
    (hp : 0 < p) (hL : 1 ≤ L) (ht : 0 < t) (hY : 2 ≤ Y)
    (hf : ContinuousOn f (Icc Y (Y ^ L)))
    (hu : ∀ x ∈ Icc Y (Y ^ L), f x ≤ x ^ (1 / 2 + t)) :
    generalPositiveWindowEnergy f p L Y ≤ Y ^ (p * L * t) / (p * t) := by
  have hYpos : 0 < Y := by linarith
  have hwindow : Y ≤ Y ^ L := by
    conv_lhs => rw [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hL
  have hpt : 0 < p * t := mul_pos hp ht
  let model : ℝ → ℝ := fun x => x ^ (1 / 2 + t)
  have hleft := general_positive_density_continuousOn hYpos hf hp.le
  have hmodel : ContinuousOn model (Icc Y (Y ^ L)) :=
    continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)
  have hright := general_positive_density_continuousOn hYpos hmodel hp.le
  have hpoint (x : ℝ) (hx : x ∈ Icc Y (Y ^ L)) :
      generalPositiveDensity f p x ≤ generalPositiveDensity model p x := by
    unfold generalPositiveDensity
    have hx0 := hYpos.trans_le hx.1
    have hroot := Real.sqrt_nonneg x
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (div_nonneg (le_max_right _ _) hroot)
        (div_le_div_of_nonneg_right (max_le_max (hu x hx) le_rfl) hroot) hp.le) hx0.le
  calc
    generalPositiveWindowEnergy f p L Y ≤ generalPositiveWindowEnergy model p L Y := by
      unfold generalPositiveWindowEnergy
      exact integral_mono_on hwindow
        (hleft.intervalIntegrable_of_Icc hwindow) (hright.intervalIntegrable_of_Icc hwindow) hpoint
    _ = (Y ^ (p * L * t) - Y ^ (p * t)) / (p * t) :=
      generalPositiveWindowEnergy_power_model hp hL ht (by linarith)
    _ ≤ Y ^ (p * L * t) / (p * t) := by
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hYpos.le _)) hpt.le

/-- The attributed arithmetic upper passes to every positive real moment and power window. -/
theorem generalWeightedEnergy_eventual_upper {d : Nat.Primes} (hd : AllowedPrime d)
    {p L t : ℝ} (hp : 0 < p) (hL : 1 ≤ L) (ht : 0 < t) (ht1 : t < 1 / 2) :
    ∀ᶠ Y : ℝ in atTop, generalWeightedEnergy d p L Y ≤ Y ^ (p * L * t) / (p * t) := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 (weightedRamp_eventual_upper hd ht ht1)
  filter_upwards [eventually_ge_atTop (max B (2 : ℝ))] with Y hY
  have hY2 := (le_max_right B 2).trans hY
  apply general_positive_energy_le_of_pointwise_upper hp hL ht hY2
    (weightedRamp_continuousOn d (by linarith))
  exact fun x hx => hB x ((le_max_left B 2).trans (hY.trans hx.1))


/-- Select one matching upper window beyond each requested bound, for this fixed prime. -/
theorem generalWeightedEnergy_cofinal_upper {d : Nat.Primes} (hd : AllowedPrime d)
    {p L t : ℝ} (hp : 0 < p) (hL : 1 ≤ L) (ht : 0 < t) (ht1 : t < 1 / 2) :
    ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      generalWeightedEnergy d p L Y ≤ (p * t)⁻¹ * Y ^ (p * L * t) := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (generalWeightedEnergy_eventual_upper hd hp hL ht ht1)
  intro B
  refine ⟨max (max B 2) Y₀, le_max_left _ _, ?_⟩
  simpa only [div_eq_mul_inv, mul_comm] using hY₀ _ (le_max_right _ _)

end Zeta23.OPICATerminal.Weighted
