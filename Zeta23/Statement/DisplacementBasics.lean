import Zeta23.Statement.SeamClosed
import Mathlib.Tactic.Linarith

/-! Reflection and closed-strip bounds for the actual zeta-zero carrier. -/

noncomputable section

namespace Zeta23.OPICARound4.ArithmeticFrontier

/-- A zero-free half-plane `Re ρ ≤ θ` bounds every displacement by `θ - 1/2`,
because the zeros are symmetric under `ρ ↦ 1 - conj ρ`. -/
theorem abs_re_sub_half_le_of_re_le {θ : ℝ}
    (hθ : ∀ ρ ∈ zetaZeroConfig.carrier, ρ.re ≤ θ) :
    ∀ ρ ∈ zetaZeroConfig.carrier, |ρ.re - 1 / 2| ≤ θ - 1 / 2 := by
  intro ρ hρ
  have h1 := hθ ρ hρ
  have h2 := hθ (reflect ρ) (zetaZeroConfig.reflect_mem ρ hρ)
  have hre : (reflect ρ).re = 1 - ρ.re := by simp [reflect]
  rw [hre] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The closed strip gives displacement at most `1/2`. -/
theorem abs_re_sub_half_le_half :
    ∀ ρ ∈ zetaZeroConfig.carrier, |ρ.re - 1 / 2| ≤ 1 / 2 := by
  intro ρ hρ
  have h := abs_re_sub_half_le_of_re_le (θ := 1)
    (fun ρ hρ => (zetaZeroConfig.strip ρ hρ).2) ρ hρ
  linarith

end Zeta23.OPICARound4.ArithmeticFrontier
