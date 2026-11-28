import Zeta23.RHReference.DirectWindowEnergy
import Zeta23.OPICATerminal.DisplacementGrowth
import Zeta23.ExceptionalZero.NontrivialZeroConversion

/-!
# Direct displacement bounds from cofinal literal energy

The existing lower bound detects a positive maximal zero displacement on every
sufficiently late window. A cofinal energy upper bound is selected only after
the lower-bound onset and the strict power-comparison onset are known.

This exposes the quantitative conclusion `displacement ≤ κ / 3` before using
arbitrarily small arithmetic exponents to conclude the stock RH proposition.
The original spectral consumer remains a separate route.

Verification of this route is recorded separately in
`verification/direct-displacement`.
-/

set_option autoImplicit false

noncomputable section

open Filter
open Zeta23.OPICATerminal Zeta23.ExceptionalZero

namespace Zeta23.RHReference

/-- A cofinal energy upper exponent bounds the maximal zero displacement.
The coefficient is fixed before the window is selected. The nonnegative
exponent hypothesis includes `κ = 0`; no sign hypothesis on `C` is needed. -/
theorem displacement_le_of_cofinal_energy_upper {κ C : ℝ}
    (hκ : 0 ≤ κ) (hupper : CofinalWindowEnergyUpper κ C) :
    displacement ≤ κ / 3 := by
  by_contra hnot
  have ha : κ / 3 < displacement := lt_of_not_ge hnot
  let h : ℝ := (κ + 3 * displacement) / 2
  have hκh : κ < h := by dsimp [h]; linarith
  have hh : 0 < h := hκ.trans_lt hκh
  have hha : h < 3 * displacement := by dsimp [h]; linarith
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
    (eventual_literalGEnergy_ge_rpow hh hha)
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hκh)).eventually_ge_atTop (C + 1))
  obtain ⟨Y, hY, henergy⟩ := hupper (max B₀ B₁)
  have hYmax : max B₀ B₁ ≤ Y := (le_max_left _ _).trans hY
  have hY₂ : 2 ≤ Y := (le_max_right _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have hlower := hB₀ Y ((le_max_left _ _).trans hYmax)
  have hcoefficient : C < Y ^ (h - κ) := by
    have hb := hB₁ Y ((le_max_right _ _).trans hYmax)
    linarith
  have hstrict : C * Y ^ κ < Y ^ h := by
    calc
      C * Y ^ κ < Y ^ (h - κ) * Y ^ κ :=
        mul_lt_mul_of_pos_right hcoefficient (Real.rpow_pos_of_pos hYpos _)
      _ = Y ^ h := by rw [← Real.rpow_add hYpos, sub_add_cancel]
  exact (not_lt_of_ge (hlower.trans henergy)) hstrict

/-- One fixed arithmetic window exponent already bounds every zero's
displacement. The amplitude changes the comparison onset, not the bound. -/
theorem displacement_le_of_cofinal_literal_windows {t A : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A)
    (hupper : CofinalLiteralWindowUpper t A) :
    displacement ≤ t := by
  have hb := displacement_le_of_cofinal_energy_upper
    (show 0 ≤ 3 * t by positivity)
    (cofinal_energy_upper_of_windows ht hA hupper)
  calc
    displacement ≤ (3 * t) / 3 := hb
    _ = t := by ring

/-- Arbitrarily small positive exponents force zero maximal displacement.
The arithmetic exponent is fixed before requesting any supplied window. -/
theorem displacement_eq_zero_of_direct_windows
    (hupper : DirectArithmeticWindowSupply) : displacement = 0 := by
  apply le_antisymm ?_ displacement_nonneg
  by_contra hnot
  have ha : 0 < displacement := lt_of_not_ge hnot
  have ht : 0 < displacement / 3 := by positivity
  have hb := displacement_le_of_cofinal_literal_windows ht
    (by norm_num : (0 : ℝ) ≤ 1) (hupper (displacement / 3) ht)
  linarith

/-- Direct conditional consumer of Mathlib's exact RH statement. The final
step only converts its nontrivial-zero hypotheses to the native zero carrier. -/
theorem riemannHypothesis_of_direct_windows_via_displacement
    (hupper : DirectArithmeticWindowSupply) : RiemannHypothesis := by
  intro s hz htriv hs1
  have hm : s ∈ zetaZeroConfig.carrier :=
    isNontrivialZero_of_mathlib_nontrivialZero hz htriv hs1
  have hb := displacement_bound s hm
  rw [displacement_eq_zero_of_direct_windows hupper] at hb
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))

end Zeta23.RHReference

#print axioms Zeta23.RHReference.displacement_le_of_cofinal_energy_upper
#print axioms Zeta23.RHReference.displacement_le_of_cofinal_literal_windows
#print axioms Zeta23.RHReference.displacement_eq_zero_of_direct_windows
#print axioms Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement
