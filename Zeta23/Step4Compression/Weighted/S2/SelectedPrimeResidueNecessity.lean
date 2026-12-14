import Zeta23.Step4Compression.Weighted.S2.SelectedPrimeConsequences

/-! The selected-prime cancellation obligation and its necessary direction.
This module uses no contour shift or external seven-eighths input. -/

namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal.Weighted Filter Real
noncomputable section

/-- Selected cancellation with strict exponent slack. There is no universal
quantifier over allowed primes and no prime choice depending on the horizon. -/
def selected_residue_cancellation_target : Prop :=
  ∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∃ θ : ℝ, 1 / 2 < θ ∧ θ < β ∧
        ∀ ρ : ℂ, θ < ρ.re → weightedResidue d ρ = 0

/-- A full-range pointwise supplier necessarily provides selected cancellation
strictly to the left of each requested exponent. No contour premise is used. -/
theorem selected_residue_cancellation_of_pointwise_supplier
    (hs : selected_prime_pointwise_supplier_target) :
    selected_residue_cancellation_target := by
  intro β T hβ hβ1 hT
  obtain ⟨θ, hθ, hθβ⟩ := exists_between hβ
  obtain ⟨d, hd, hAvoid, hupper⟩ := hs θ T hθ (hθβ.trans hβ1) hT
  refine ⟨d, hd, ?_, θ, hθ, hθβ, ?_⟩
  · intro χ s hsre hsim
    exact hAvoid χ s (hθβ.le.trans hsre) hsim
  · intro ρ hρ
    exact weightedResidue_eq_zero_of_selected_prime_upper d θ T hd hθ hT hAvoid hupper hρ

end
end Zeta23.Step4Compression.Weighted.S2
