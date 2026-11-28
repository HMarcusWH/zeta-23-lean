import Zeta23.OPICATerminal.LiteralEnergyGrowth
import Zeta23.OPICATerminal.DisplacementCore

/-! Supplier-free maximal-displacement lower bound; exact declarations moved from PowerDetectorSupply. -/
noncomputable section
open Set Filter
open Zeta23.OPICARound6.PrimeDeficit
namespace Zeta23.OPICATerminal

/-- Sharp open exponent range for the fixed 3/2 window. -/
theorem eventual_literalGEnergy_ge_rpow {h : ℝ} (hh : 0 < h)
    (hha : h < 3*displacement) :
    ∀ᶠ Y in atTop, Y^h ≤ literalGEnergy Y := by
  let a := displacement
  have ha : 0 < a := by dsimp [a]; linarith
  have hhalf : a ≤ 1/2 := displacement_le_half
  have hratio : h/(2*a) < 3/2 :=
    (div_lt_iff₀ (by positivity : 0 < 2*a)).2 (by dsimp [a]; linarith)
  have hmax : max (1:ℝ) (h/(2*a)) < 3/2 :=
    max_lt_iff.mpr ⟨by norm_num,hratio⟩
  obtain ⟨c,hc,hc'⟩ := exists_between hmax
  have hc1 : 1 < c := (le_max_left _ _).trans_lt hc
  have hcpos : 0 < c := by linarith
  have hhc : h < 2*a*c := by
    have ht := (div_lt_iff₀ (by positivity : 0 < 2*a)).1 ((le_max_right _ _).trans_lt hc)
    linarith
  have ht : h/(2*c) < a :=
    (div_lt_iff₀ (by positivity : 0 < 2*c)).2 (by nlinarith [hhc])
  obtain ⟨t,ht1,ht2⟩ := exists_between ht
  have ht0 : 0 < t := (div_pos hh (by positivity : 0 < 2*c)).trans ht1
  let θ := 1/2+t
  have hθ : 1/2 < θ := by dsimp [θ]; linarith
  have hθ' : θ < 1 := by dsimp [θ]; linarith
  have hm : h < c*(2*θ-1) := by
    have := (div_lt_iff₀ (by positivity : 0 < 2*c)).1 ht1
    dsimp [θ]
    nlinarith
  obtain ⟨ρ,hρ,hr⟩ := exists_right_zero_of_lt_displacement hθ.le
    (show θ-1/2 < displacement by
      change θ-1/2 < a
      dsimp [θ]
      linarith)
  exact eventual_energy_growth_of_right_zero hc1 hc' hθ hθ' hm ρ hρ hr

end Zeta23.OPICATerminal
