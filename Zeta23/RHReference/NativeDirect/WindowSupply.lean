import Zeta23.OPICATerminal.Analytic.Weighted.WeightedArithmeticUpper
import Zeta23.RHReference.CompactWindowTransfer
import Zeta23.RHReference.DirectWindowEnergy
import Zeta23.RHReference.NativeDirect.RateTransfer

/-! Complete literal windows from rate transfer and the compact weighted arithmetic bound. -/

set_option autoImplicit false

noncomputable section

open Filter
open Zeta23.OPICATerminal.Weighted
open Zeta23.OPICARound6.PrimeDeficit

namespace OPICAExtractionR1

/-- The native subpower-energy interface from the original Step 4 candidate. -/
def NativeEnergySubpower : Prop :=
  ∀ η : ℝ, 0 < η → ∀ Y₀ : ℝ,
    ∃ Y : ℝ, max Y₀ 2 ≤ Y ∧
      Zeta23.OPICARound6.PrimeDeficit.literalGEnergy Y ≤ Y ^ η

end OPICAExtractionR1

namespace Zeta23.RHReference.NativeDirect

theorem native_literal_eventual_abs_upper {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, |literalG x| ≤ x ^ (1 / 2 + t) := by
  let ε : ℝ := min (t / 4) (1 / 8)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεt : ε ≤ t / 4 := min_le_left _ _
  have hεhalf : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hexponent : 0 < 3 * (t - 2 * ε) := by linarith
  obtain ⟨d, hd, K, hK, htransfer⟩ := literal_ramp_cube_le_weighted_energy hε
  let C : ℝ := K ^ 3 * (1 + 1 / (2 * ε))
  filter_upwards [eventually_ge_atTop (2 : ℝ), htransfer,
    weightedEnergy_eventual_upper hd hε hεhalf,
    (tendsto_rpow_atTop hexponent).eventually_ge_atTop C] with Y hY hrate henergy hC
  have hYpos : 0 < Y := by linarith
  have hYone : 1 ≤ Y := by linarith
  have hpow : 1 ≤ Y ^ (3 * ε) := by
    rw [← Real.rpow_zero Y]
    exact Real.rpow_le_rpow_of_exponent_le hYone (by positivity)
  have henergy' : 1 + weightedEnergy d Y ≤ (1 + 1 / (2 * ε)) * Y ^ (3 * ε) := by
    rw [add_mul, one_mul, one_div_mul_eq_div]
    exact add_le_add hpow henergy
  have hcube : |literalG Y| ^ 3 ≤ (Y ^ (1 / 2 + t)) ^ 3 := by
    calc
      |literalG Y| ^ 3 ≤ K ^ 3 * Y ^ (3 / 2 + 3 * ε) * (1 + weightedEnergy d Y) := hrate
      _ ≤ K ^ 3 * Y ^ (3 / 2 + 3 * ε) * ((1 + 1 / (2 * ε)) * Y ^ (3 * ε)) :=
        mul_le_mul_of_nonneg_left henergy' (by positivity)
      _ = C * (Y ^ (3 / 2 + 3 * ε) * Y ^ (3 * ε)) := by dsimp [C]; ring
      _ ≤ Y ^ (3 * (t - 2 * ε)) * (Y ^ (3 / 2 + 3 * ε) * Y ^ (3 * ε)) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (Y ^ (1 / 2 + t)) ^ 3 := by
        rw [← Real.rpow_add hYpos, ← Real.rpow_add hYpos,
          ← Real.rpow_natCast (Y ^ (1 / 2 + t)) 3, ← Real.rpow_mul hYpos.le]
        congr 1
        push_cast
        ring
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.rpow_nonneg hYpos.le _) (by decide)).mp hcube

theorem native_literal_eventual_upper {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, literalG x ≤ x ^ (1 / 2 + t) :=
  (native_literal_eventual_abs_upper ht).mono (fun x hx => (le_abs_self (literalG x)).trans hx)

theorem native_literal_windows : DirectArithmeticWindowSupply :=
  fun _ ht => cofinal_literal_windows_of_eventual_upper_one (native_literal_eventual_upper ht)

theorem nativeEnergySubpower_of_direct_windows
    (hW : DirectArithmeticWindowSupply) : OPICAExtractionR1.NativeEnergySubpower := by
  intro η hη B
  let t : ℝ := η / 6
  have ht : 0 < t := by dsimp [t]; positivity
  have hgap : 0 < η - 3 * t := by dsimp [t]; linarith
  have hupper := cofinal_energy_upper_of_windows ht (by norm_num : (0 : ℝ) ≤ 1) (hW t ht)
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hgap).eventually_ge_atTop ((1 : ℝ) ^ 2 / (2 * t)))
  obtain ⟨Y, hY, hE⟩ := hupper (max B X)
  have hYpos : 0 < Y := by have hY₂ := (le_max_right (max B X) (2 : ℝ)).trans hY; linarith
  have hXY : X ≤ Y := (le_max_right B X).trans ((le_max_left _ _).trans hY)
  refine ⟨Y, max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hY))
    ((le_max_right _ _).trans hY), ?_⟩
  calc
    literalGEnergy Y ≤ (1 ^ 2 / (2 * t)) * Y ^ (3 * t) := hE
    _ ≤ Y ^ (η - 3 * t) * Y ^ (3 * t) :=
      mul_le_mul_of_nonneg_right (hX Y hXY) (Real.rpow_nonneg hYpos.le _)
    _ = Y ^ η := by rw [← Real.rpow_add hYpos, sub_add_cancel]

theorem native_literal_energy_subpower : OPICAExtractionR1.NativeEnergySubpower :=
  nativeEnergySubpower_of_direct_windows native_literal_windows

end Zeta23.RHReference.NativeDirect
