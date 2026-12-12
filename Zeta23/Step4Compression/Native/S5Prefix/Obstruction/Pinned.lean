import Zeta23.Step4Compression.Native.S5Prefix.Obstruction.Excursion

open Zeta23.Step4Compression.Native.S5 Zeta23.OPICATerminal
noncomputable section
namespace Zeta23.Step4Compression.Native.S5Prefix.Obstruction

theorem cofinalAt_iff (j : ℕ) (θ : ℝ) :
    CofinalAt j θ displacement ↔ quadContraction j θ := Iff.rfl

theorem not_quadContraction_of_lower (j : ℕ) (θ : ℝ) (hj : 1 ≤ j)
    (hθ : θ < 1) (h : EventualLower j displacement) : ¬ quadContraction j θ :=
  not_cofinal j θ displacement hj hθ displacement_nonneg displacement_le_half h

theorem not_quadContraction_of_powerArc (j : ℕ) (θ : ℝ) (hj : 1 ≤ j)
    (hθ : θ < 1) (h : PowerArc j displacement) : ¬ quadContraction j θ :=
  not_cofinal_of_powerArc j θ displacement hj hθ displacement_nonneg displacement_le_half h

theorem not_quad_fixed_of_powerArc (h : ∀ j : ℕ, 1 ≤ j → PowerArc j displacement) :
    ¬ independent_signed_prefix_supplier_target := by
  rintro ⟨j, hj, θ, _, hθ, hc⟩
  exact not_quadContraction_of_powerArc j θ hj hθ (h j hj) hc

end Zeta23.Step4Compression.Native.S5Prefix.Obstruction
end
