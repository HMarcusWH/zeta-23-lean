import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-! The family-level lower bound on logarithmic growth. Extended real values
allow an unbounded family without assuming a finite upper estimate. -/

set_option autoImplicit false

noncomputable section

open Filter

namespace Zeta23.OPICATerminal.Weighted

/-- Lower logarithmic growth of the positive energy for one auxiliary prime. -/
def weightedEnergyLogRate (d : Nat.Primes) (p L : ℝ) : EReal :=
  Filter.liminf (fun Y : ℝ =>
    ((Real.log (1 + generalWeightedEnergy d p L Y) / Real.log Y : ℝ) : EReal)) atTop

/-- The supremum is taken over admissible auxiliary primes. -/
def weightedEnergyGrowthInvariant (p L : ℝ) : EReal :=
  ⨆ d : {d : Nat.Primes // AllowedPrime d}, weightedEnergyLogRate d p L

private theorem logRate_lower_of_eventual_energy_lower {d : Nat.Primes} {p L h : ℝ}
    (hLower : ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ generalWeightedEnergy d p L Y) :
    (h : EReal) ≤ weightedEnergyLogRate d p L := by
  unfold weightedEnergyLogRate
  rw [Filter.liminf_eq]
  apply le_sSup
  filter_upwards [hLower, eventually_ge_atTop (2 : ℝ)] with Y hY hLate
  have hPos : 0 < Y := (by norm_num : (0 : ℝ) < 2).trans_le hLate
  have hLogPos : 0 < Real.log Y := Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hLate)
  have hLog := Real.log_le_log (Real.rpow_pos_of_pos hPos h)
    (hY.trans (by linarith : generalWeightedEnergy d p L Y ≤ 1 + generalWeightedEnergy d p L Y))
  rw [Real.log_rpow hPos] at hLog
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hLogPos).mpr hLog)

private theorem weightedEnergyGrowthInvariant_nonneg {p L : ℝ} (hL : 1 ≤ L) :
    0 ≤ weightedEnergyGrowthInvariant p L := by
  obtain ⟨d, hd, _⟩ := exists_allowed_twistsAvoid (b := 3 / 4) (T := 0) (by norm_num)
  have hRate : (0 : EReal) ≤ weightedEnergyLogRate d p L := by
    unfold weightedEnergyLogRate
    rw [Filter.liminf_eq]
    apply le_sSup
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hLate
    have hLogPos : 0 < Real.log Y := Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hLate)
    have hEnergy : 0 ≤ generalWeightedEnergy d p L Y :=
      general_positive_window_energy_nonneg (f := weightedRamp d) hLate hL
    have hLog : 0 ≤ Real.log (1 + generalWeightedEnergy d p L Y) :=
      Real.log_nonneg (by linarith)
    exact_mod_cast div_nonneg hLog hLogPos.le
  exact hRate.trans (le_iSup (fun d : {d : Nat.Primes // AllowedPrime d} => weightedEnergyLogRate d p L) ⟨d, hd⟩)

/-- The energy growth invariant dominates `p L` times the maximal actual
zero displacement. Other arithmetic poles may increase the invariant. -/
theorem coe_displacement_mul_le_weightedEnergyGrowthInvariant {p L : ℝ}
    (hp : 1 ≤ p) (hL : 1 < L) :
    ((p * L * displacement : ℝ) : EReal) ≤ weightedEnergyGrowthInvariant p L := by
  by_contra! hBad
  obtain ⟨h, hBelow, hAbove⟩ := EReal.lt_iff_exists_real_btwn.mp hBad
  have hPos : 0 < h := by
    exact_mod_cast (weightedEnergyGrowthInvariant_nonneg hL.le).trans_lt hBelow
  obtain ⟨d, hd, hLower⟩ := exists_general_weighted_energy_growth hp hL hPos
    (EReal.coe_lt_coe_iff.mp hAbove)
  have hBound := (logRate_lower_of_eventual_energy_lower hLower).trans
    (le_iSup (fun d : {d : Nat.Primes // AllowedPrime d} => weightedEnergyLogRate d p L) ⟨d, hd⟩)
  exact (not_lt_of_ge hBound) hBelow

end Zeta23.OPICATerminal.Weighted
