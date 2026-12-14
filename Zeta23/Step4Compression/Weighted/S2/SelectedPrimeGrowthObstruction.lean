import Zeta23.Step4Compression.Weighted.S2.SelectedPrimeConsequences
import Zeta23.Step4Compression.Common.RateLemmas

/-! A surviving untwisted zero defeats every fixed amplitude at each strictly
smaller exponent, with the same allowed prime throughout. This strengthens the
earlier coefficient-one cofinal violation. It retains the attributed actual
polar/Landau support used by `SelectedPrimeConsequences`; it constructs neither
an off-critical zero nor an independent selected-prime supplier. -/

noncomputable section
open DirichletCharacter Filter

namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common

/-- No fixed-amplitude eventual upper survives an actual untwisted zero in
the avoided band. The auxiliary prime is fixed before amplitude and horizon. -/
theorem cofinal_primeError_amplitude_violations_of_untwisted_zero
    (d : Nat.Primes) (β T : ℝ) (hd : AllowedPrime d)
    (hβ : 1 / 2 < β) (hT : 0 ≤ T) (hAvoid : TwistsAvoid d β T)
    (χ : DirichletCharacter ℂ 18480) {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hr : β < ρ.re) (hi : |ρ.im| ≤ T) :
    ∀ C B : ℝ, ∃ x : ℝ, B ≤ x ∧
      C * x ^ (β - 1) < primeError (d : ℕ) 18480 x := by
  obtain ⟨γ, hβγ, hγρ⟩ := exists_between hr
  have hγ : 1 / 2 < γ := hβ.trans hβγ
  have hAvoidγ : TwistsAvoid d γ T := by
    intro ξ s hs ht
    exact hAvoid ξ s (hβγ.le.trans hs) ht
  intro C B
  obtain ⟨A, hA⟩ := eventual_strict_power_gap (γ - 1) (β - 1) C (by linarith)
  obtain ⟨x, hx, hviolation⟩ := cofinal_primeError_violations_of_untwisted_zero
    d γ T hd hγ hT hAvoidγ χ hz hγρ hi (max B A)
  exact ⟨x, (le_max_left B A).trans hx,
    (hA x ((le_max_right B A).trans hx)).trans hviolation⟩

end Zeta23.Step4Compression.Weighted.S2
