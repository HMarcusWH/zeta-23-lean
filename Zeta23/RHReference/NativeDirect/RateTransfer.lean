import Zeta23.OPICATerminal.Analytic.Weighted.WeightedGrowth
import Zeta23.OPICATerminal.Analytic.LiteralRampBound.DisplacementBound

/-! Compare the weighted energy and the literal ramp using the actual zero displacement. -/

set_option autoImplicit false

noncomputable section

open Filter
open Zeta23.OPICATerminal
open Zeta23.OPICATerminal.Weighted
open Zeta23.OPICATerminal.LiteralRampBound
open Zeta23.OPICARound6.PrimeDeficit

namespace Zeta23.RHReference.NativeDirect

/-- A fixed auxiliary prime controls the cube of the literal ramp on a tail. -/
theorem literal_ramp_cube_le_weighted_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ Y : ℝ in atTop,
        |literalG Y| ^ 3 ≤ K ^ 3 * Y ^ (3 / 2 + 3 * ε) * (1 + weightedEnergy d Y) := by
  obtain ⟨K, hK, hbound⟩ := literal_ramp_abs_le_displacement
  have hcube (Y : ℝ) (hY : 2 ≤ Y) :
      |literalG Y| ^ 3 ≤ K ^ 3 * Y ^ (3 / 2 + 3 * displacement) := by
    have hY₀ : 0 ≤ Y := by linarith
    calc
      |literalG Y| ^ 3 ≤ (K * Y ^ (1 / 2 + displacement)) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (hbound Y hY) _
      _ = K ^ 3 * Y ^ (3 / 2 + 3 * displacement) := by
        rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 / 2 + displacement)) 3,
          ← Real.rpow_mul hY₀]
        congr 2
        push_cast
        ring
  by_cases hsmall : displacement ≤ ε
  · obtain ⟨d, hd, _⟩ :=
      exists_allowed_twistsAvoid (b := 3 / 4) (T := 0) (by norm_num)
    refine ⟨d, hd, K, hK, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
    have hY₁ : 1 ≤ Y := by linarith
    have hpower : Y ^ (3 / 2 + 3 * displacement) ≤ Y ^ (3 / 2 + 3 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hY₁ (by linarith)
    exact (hcube Y hY).trans
      ((mul_le_mul_of_nonneg_left hpower (by positivity)).trans
        (le_mul_of_one_le_right (by positivity)
          (by linarith [weightedEnergy_nonneg (d := d) hY])))
  · have hgap : 0 < 3 * (displacement - ε) := by linarith
    have hbelow : 3 * (displacement - ε) < 3 * displacement := by linarith
    obtain ⟨d, hd, hgrowth⟩ := exists_weighted_energy_growth hgap hbelow
    refine ⟨d, hd, K, hK, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ), hgrowth] with Y hY hlower
    have hYpos : 0 < Y := by linarith
    calc
      |literalG Y| ^ 3 ≤ K ^ 3 * Y ^ (3 / 2 + 3 * displacement) := hcube Y hY
      _ = K ^ 3 * Y ^ (3 / 2 + 3 * ε) * Y ^ (3 * (displacement - ε)) := by
        rw [mul_assoc, ← Real.rpow_add hYpos]
        congr 2
        ring
      _ ≤ K ^ 3 * Y ^ (3 / 2 + 3 * ε) * (1 + weightedEnergy d Y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Zeta23.RHReference.NativeDirect
