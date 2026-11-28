import Zeta23.ExceptionalZero.NontrivialZeroConversion
import Zeta23.OPICATerminal.Analytic.Weighted.WeightedArithmeticUpper
import Zeta23.OPICATerminal.Analytic.Weighted.WeightedGrowth

/-! Weighted displacement benchmark, independent of the literal-window consumers. -/

set_option autoImplicit false

noncomputable section

open Filter
open Zeta23.ExceptionalZero
open Zeta23.OPICATerminal
open Zeta23.OPICATerminal.Weighted

namespace Zeta23.RHReference

theorem displacement_le_of_all_weighted_cofinal_upper {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hu : ∀ d : Nat.Primes, AllowedPrime d → ∃ C : ℝ,
      ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ weightedEnergy d Y ≤ C * Y ^ κ) :
    displacement ≤ κ / 3 := by
  by_contra hnot
  let h : ℝ := (κ + 3 * displacement) / 2
  have hκh : κ < h := by dsimp [h]; linarith [lt_of_not_ge hnot]
  have hlt : h < 3 * displacement := by dsimp [h]; linarith [lt_of_not_ge hnot]
  obtain ⟨d, hd, hgrowth⟩ := exists_weighted_energy_growth (hκ.trans_lt hκh) hlt
  obtain ⟨C, hupper⟩ := hu d hd
  obtain ⟨X, hX⟩ := eventually_atTop.mp hgrowth
  obtain ⟨X', hX'⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hκh)).eventually_ge_atTop (C + 1))
  obtain ⟨Y, hY, henergy⟩ := hupper (max X X')
  have hlate := (le_max_left (max X X') (2 : ℝ)).trans hY
  have hYpos : 0 < Y := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_right _ _).trans hY)
  have hlower := hX Y ((le_max_left X X').trans hlate)
  have hcoefficient : C < Y ^ (h - κ) := by
    have hle := hX' Y ((le_max_right X X').trans hlate)
    linarith
  have hcontradiction : weightedEnergy d Y < Y ^ h := by
    calc
      weightedEnergy d Y ≤ C * Y ^ κ := henergy
      _ < Y ^ (h - κ) * Y ^ κ :=
        mul_lt_mul_of_pos_right hcoefficient (Real.rpow_pos_of_pos hYpos _)
      _ = Y ^ h := by rw [← Real.rpow_add hYpos, sub_add_cancel]
  exact (not_lt_of_ge hlower) hcontradiction

theorem riemannHypothesis_native_weighted_displacement : RiemannHypothesis := by
  have hzero : displacement = 0 := by
    apply le_antisymm ?_ displacement_nonneg
    by_contra hnot
    let t := displacement / 3
    have ht : 0 < t := by dsimp [t]; linarith
    have ht' : t < 1 / 2 := by dsimp [t]; linarith [displacement_le_half]
    have hdisp := displacement_le_of_all_weighted_cofinal_upper
      (κ := 3 * t) (by positivity) (by
        intro d hd
        obtain ⟨X, hX⟩ := eventually_atTop.mp (weightedEnergy_eventual_upper hd ht ht')
        refine ⟨1 / (2 * t), fun B => ⟨max (max B 2) X, le_max_left _ _, ?_⟩⟩
        rw [one_div_mul_eq_div]
        exact hX _ (le_max_right _ _))
    dsimp [t] at hdisp
    linarith
  intro s hz htriv hs1
  have hs : s ∈ zetaZeroConfig.carrier :=
    isNontrivialZero_of_mathlib_nontrivialZero hz htriv hs1
  have hb := displacement_bound s hs
  rw [hzero] at hb
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))

end Zeta23.RHReference
