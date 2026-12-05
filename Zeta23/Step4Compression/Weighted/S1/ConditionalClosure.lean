import Zeta23.Step4Compression.Weighted.S1.Targets
import Zeta23.Step4Compression.Common.RateLemmas
import Zeta23.Step4Compression.Common.Displacement

namespace Zeta23.Step4Compression.Weighted.S1
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common Filter
noncomputable section

/-- Smaller selected-prime cofinal interface. This is a conditional theorem;
the target proposition is not proved here. -/
theorem rh_of_selected_prime_cofinal_supplier
    (hs : selected_prime_cofinal_supplier_target) : RiemannHypothesis := by
  apply displacement_zero_iff_stock_rh.mp
  apply le_antisymm ?_ displacement_nonneg
  by_contra hn
  have ha : 0 < displacement := lt_of_not_ge hn
  let θ : ℝ := 1 / 2 + 2 * displacement / 3
  have hθ : 1 / 2 < θ := by dsimp [θ]; linarith
  have hθa : θ - 1 / 2 < displacement := by dsimp [θ]; linarith
  obtain ⟨ρ, hρ, hr⟩ := exists_right_zero_of_lt_displacement hθ.le hθa
  obtain ⟨b, hb, hbρ⟩ := exists_between (hθ.trans hr)
  obtain ⟨d, hd, hAvoid, hg⟩ := hs displacement b |ρ.im| ha hb (abs_nonneg _)
  obtain ⟨_, C, hC, hu⟩ := hg
  have hm : 2 * displacement < (2 : ℝ) * (3 / 2) * (ρ.re - 1 / 2) := by
    dsimp [θ] at hr
    linarith
  have hl := eventual_general_weighted_energy_growth_of_right_zero hd hb hbρ hρ hAvoid
    (p := 2) (L := 3 / 2) (h := 2 * displacement) (by norm_num) (by norm_num)
    (by linarith) hm
  obtain ⟨B, hB⟩ := eventually_atTop.mp hl
  obtain ⟨B', hB'⟩ := eventual_strict_power_gap (2 * displacement) displacement C (by linarith)
  obtain ⟨Y, hY, hYU⟩ := hu (max B B')
  have hlate : max B B' ≤ Y := (le_max_left _ _).trans hY
  have hY2 : 2 ≤ Y := (le_max_right _ _).trans hY
  have hYL := hB Y ((le_max_left _ _).trans hlate)
  rw [generalWeightedEnergy_two_three_halves d Y hY2] at hYL
  exact (not_lt_of_ge (hYL.trans hYU)) (hB' Y ((le_max_right _ _).trans hlate))

end
end Zeta23.Step4Compression.Weighted.S1
