import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedArithmeticUpper
import Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
import Zeta23.RHReference.DirectWindowContract

/-! The generalized weighted rate theorem supplies the existing native window contract. -/

noncomputable section

open Set
open Zeta23.OPICATerminal.Weighted
open Zeta23.OPICARound6.PrimeDeficit

namespace Zeta23.RHReference.NativeDirect

/-- Any admitted weighted observation geometry supplies the native 3/2 literal windows. -/
theorem generalizedNativeLiteralWindows {p L : ℝ} (hp : 1 ≤ p) (hL : 1 < L) :
    DirectArithmeticWindowSupply := by
  intro t ht B
  let ε : ℝ := min (t / 4) (1 / 8)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεhalf : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hεt : ε ≤ t / 4 := min_le_left _ _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hr : 0 < p * L := mul_pos hp0 hL0
  have hκ : 0 ≤ p * L * ε := (mul_pos hr hε).le
  have hC : 0 ≤ (p * ε)⁻¹ := (inv_pos.mpr (mul_pos hp0 hε)).le
  have heq : p * L * ε / (p * L) = ε := (div_eq_iff hr.ne').2 (by ring)
  have ht' : ε + p * L * ε / (p * L) < t := by rw [heq]; linarith
  obtain ⟨d, hd, K, hK, htransfer⟩ := exists_eventually_literal_abs_rate_transfer hp hL hε
  obtain ⟨Y, hY, hbound⟩ :=
    cofinal_literal_abs_upper_windows_of_weighted_rate_transfer (d := d) (U := 3 / 2)
      hp hL (by norm_num) hK hC hκ ht' htransfer
      (generalWeightedEnergy_cofinal_upper hd hp0 hL.le hε hεhalf) B
  refine ⟨Y, hY, fun x hx => ?_⟩
  simpa only [one_mul] using (le_abs_self (literalG x)).trans (hbound x hx)

end Zeta23.RHReference.NativeDirect
