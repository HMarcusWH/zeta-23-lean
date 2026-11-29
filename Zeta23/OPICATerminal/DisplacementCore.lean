import Zeta23.Statement.DisplacementBasics

/-! Maximal zero displacement, with selection strictly below the supremum. -/

noncomputable section

open Zeta23.OPICARound4.ArithmeticFrontier

namespace Zeta23.OPICATerminal

def displacementSet : Set ℝ :=
  insert 0 ((fun ρ : ℂ => |ρ.re-1/2|) '' zetaZeroConfig.carrier)

def displacement : ℝ := sSup displacementSet

theorem zero_mem_displacementSet : (0:ℝ) ∈ displacementSet := by
  simp [displacementSet]

theorem displacementSet_bddAbove : BddAbove displacementSet := by
  refine ⟨1/2,?_⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨ρ,hρ,rfl⟩
  · norm_num
  · exact abs_re_sub_half_le_half ρ hρ

theorem displacement_nonneg : 0 ≤ displacement :=
  le_csSup displacementSet_bddAbove zero_mem_displacementSet

theorem displacement_le_half : displacement ≤ 1/2 := by
  apply csSup_le ⟨0,zero_mem_displacementSet⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨ρ,hρ,rfl⟩
  · norm_num
  · exact abs_re_sub_half_le_half ρ hρ

theorem displacement_bound (ρ : ℂ) (hρ : ρ ∈ zetaZeroConfig.carrier) :
    |ρ.re-1/2| ≤ displacement := by
  apply le_csSup displacementSet_bddAbove
  exact Set.mem_insert_of_mem _ ⟨ρ,hρ,rfl⟩

theorem exists_right_zero_of_lt_displacement {θ : ℝ}
    (hθ : 1/2 ≤ θ) (ha : θ-1/2 < displacement) :
    ∃ ρ ∈ zetaZeroConfig.carrier, θ < ρ.re := by
  by_contra hn
  have hbound : ∀ ρ ∈ zetaZeroConfig.carrier, ρ.re ≤ θ :=
    fun ρ hρ => le_of_not_gt (fun hgt => hn ⟨ρ,hρ,hgt⟩)
  have hs : displacement ≤ θ-1/2 := by
    apply csSup_le ⟨0,zero_mem_displacementSet⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨ρ,hρ,rfl⟩
    · linarith
    · exact abs_re_sub_half_le_of_re_le hbound ρ hρ
  exact (not_le_of_gt ha) hs

end Zeta23.OPICATerminal
