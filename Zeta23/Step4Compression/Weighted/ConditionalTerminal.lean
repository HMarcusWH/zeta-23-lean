import Zeta23.OPICATerminal.Analytic.Weighted.WeightedGrowth
import Zeta23Arithmetic.NativePrincipal
import Zeta23.Step4Compression.Common.RateLemmas
import Zeta23.Step4Compression.Common.Displacement

namespace Zeta23.Step4Compression.Weighted
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common Zeta23Arithmetic.Principal Filter Set Real
noncomputable section

theorem energy_upper_of_pointwise_premise (d : Nat.Primes) (_hd : AllowedPrime d)
    (t : ℝ) (ht : 0 < t)
    (hu : ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (t - 1 / 2)) :
    ∀ᶠ Y : ℝ in atTop, weightedEnergy d Y ≤ Y ^ (3 * t) / (2 * t) := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_ge_atTop (max B (2 : ℝ))] with Y hY
  have hY2 : 2 ≤ Y := (le_max_right B 2).trans hY
  have hYpos : 0 < Y := by linarith
  have hupper (x : ℝ) (hx : x ∈ Icc Y (Y ^ (3 / 2 : ℝ))) :
      weightedRamp d x ≤ 1 * x ^ (1 / 2 + t) := by
    have hx0 : 0 < x := hYpos.trans_le hx.1
    have hxB : B ≤ x := (le_max_left B 2).trans (hY.trans hx.1)
    rw [one_mul]
    calc
      weightedRamp d x ≤ x * x ^ (t - 1 / 2) :=
        mul_le_mul_of_nonneg_left (hB x hxB) hx0.le
      _ = x ^ (1 : ℝ) * x ^ (t - 1 / 2) := by rw [Real.rpow_one]
      _ = x ^ (1 / 2 + t) := by
        rw [← Real.rpow_add hx0]
        congr 1; ring
  calc
    weightedEnergy d Y ≤ ((1 : ℝ)^2 / (2 * t)) * Y ^ (3 * t) :=
      OPICAExtractionR1.window_energy_bound (weightedRamp d) hY2 ht zero_le_one
        (weightedRamp_continuousOn d hYpos) hupper
    _ = Y ^ (3 * t) / (2 * t) := by ring

theorem displacement_le_of_all_cofinal_upper (κ : ℝ) (hκ : 0 ≤ κ)
    (hu : ∀ d : Nat.Primes, AllowedPrime d → ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ weightedEnergy d Y ≤ C * Y ^ κ) :
    displacement ≤ κ / 3 := by
  by_contra hn
  have hgap : κ < 3 * displacement := by linarith [lt_of_not_ge hn]
  obtain ⟨h, hκh, hha⟩ := exists_between hgap
  obtain ⟨d, hd, hg⟩ := exists_weighted_energy_growth (hκ.trans_lt hκh) hha
  obtain ⟨C, hC, hupper⟩ := hu d hd
  obtain ⟨B, hB⟩ := eventually_atTop.mp hg
  obtain ⟨B', hB'⟩ := eventual_strict_power_gap h κ C hκh
  obtain ⟨Y, hY, hYU⟩ := hupper (max B B')
  have hlate : max B B' ≤ Y := (le_max_left _ _).trans hY
  exact (not_lt_of_ge ((hB Y ((le_max_left _ _).trans hlate)).trans hYU))
    (hB' Y ((le_max_right _ _).trans hlate))

theorem principal_upper_family_of_parameter_upper_of_tolerance
    (h : ∀ d : Nat.Primes, AllowedPrime d → ∀ η : ℝ, 0 < η →
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (-1 / 2 + η)) :
    ∀ β : ℝ, 1 / 2 < β → β < 1 → PrincipalWeightedUpper β := by
  intro β hb hb1 d hd
  refine ⟨allowed_prime_facts hd, ?_⟩
  have hu := h d hd (β - 1 / 2) (by linarith)
  have he : (-1 / 2 : ℝ) + (β - 1 / 2) = β - 1 := by ring
  simpa only [he] using hu

end
end Zeta23.Step4Compression.Weighted
