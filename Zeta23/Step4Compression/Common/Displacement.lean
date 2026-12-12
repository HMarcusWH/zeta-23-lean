import Zeta23.OPICATerminal.DisplacementCore
import Zeta23.ExceptionalZero.NontrivialZeroConversion

namespace Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal

theorem displacement_zero_iff_stock_rh : Zeta23.OPICATerminal.displacement = 0 ↔ RiemannHypothesis := by
  constructor
  · intro h s hz htriv hs1
    have hs : s ∈ Zeta23.zetaZeroConfig.carrier :=
      Zeta23.ExceptionalZero.isNontrivialZero_of_mathlib_nontrivialZero hz htriv hs1
    have hb := displacement_bound s hs
    rw [h] at hb
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))
  · intro h
    apply le_antisymm ?_ displacement_nonneg
    unfold Zeta23.OPICATerminal.displacement
    apply csSup_le ⟨0, zero_mem_displacementSet⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨ρ, hρ, rfl⟩
    · exact le_rfl
    · have hρ' : Zeta23.IsNontrivialZero ρ := by simpa using hρ
      have hr : ρ.re = 1 / 2 := h ρ hρ'.1 hρ'.not_trivial.1 hρ'.not_trivial.2
      simp [hr]

end Zeta23.Step4Compression.Common
