import Zeta23.Step4Compression.Weighted.S2.Targets
import Zeta23.Step4Compression.Common.Displacement
import Zeta23Arithmetic.New.Endgame.OneSidedCriterion

namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common Filter Real Zeta23.CCM
noncomputable section

/-- Same selected prime throughout. Nonnegative real residue is required
at every real x>β, and not only at the target complex zero. -/
theorem entireL_ne_zero_of_selected_prime_upper
    (d : Nat.Primes) (β : ℝ) (ρ : ℂ) (hd : AllowedPrime d)
    (hβ : 1 / 2 < β) (_hβ1 : β < 1) (hρ : ρ ∈ zetaZeroConfig.carrier)
    (hr : β < ρ.re) (hAvoid : TwistsAvoid d β |ρ.im|)
    (hupper : ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) : False := by
  have hreal : ∀ x : ℝ, β < x → 0 ≤ (weightedResidue d (x : ℂ)).re := by
    intro x hx
    by_cases hz : weightedResidue d (x : ℂ) = 0
    · simp [hz]
    · exact (weightedResidue_positive_real hβ (abs_nonneg _) hAvoid x hx hz).1.le
  have he : ∀ᶠ v : ℝ in atTop,
      primeError (d : ℕ) 18480 (Real.exp v) ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually hupper] with v hv
    rw [Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp] at hv
    simpa [mul_comm] using hv
  have hz := (isPolar_weighted_primeError d hd).landau
    (show 0 < β by linarith) hreal he hr
  exact (weightedResidue_ne_zero_at_actual_zero hρ hr.le le_rfl hAvoid) hz

theorem rh_of_selected_prime_pointwise_supplier
    (hs : selected_prime_pointwise_supplier_target) : RiemannHypothesis := by
  apply displacement_zero_iff_stock_rh.mp
  apply le_antisymm ?_ displacement_nonneg
  by_contra hn
  have ha : 0 < displacement := lt_of_not_ge hn
  obtain ⟨ρ, hρ, hr⟩ := exists_right_zero_of_lt_displacement
    (θ := (1 / 2 : ℝ)) le_rfl (by simpa using ha)
  obtain ⟨β, hβ, hbρ⟩ := exists_between hr
  have hβ1 : β < 1 := hbρ.trans_le (zetaZeroConfig.strip ρ hρ).2
  obtain ⟨d, hd, hAvoid, hu⟩ := hs β |ρ.im| hβ hβ1 (abs_nonneg _)
  exact entireL_ne_zero_of_selected_prime_upper d β ρ hd hβ hβ1 hρ hbρ hAvoid hu

end
end Zeta23.Step4Compression.Weighted.S2
