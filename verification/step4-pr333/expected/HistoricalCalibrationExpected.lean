import Zeta23.Step4Compression.Weighted.S2.Targets

namespace Step4PR333Expected.HistoricalCalibration
open Zeta23.OPICATerminal.Weighted Filter

/-- Historical control only: the independently stated selected-prime
pointwise interface, with the old upper permitted only in this replay. -/
def SelectedPrime : Prop :=
  ∀ β T : ℝ, 1/2<β → β<1 → 0≤T →
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d:ℕ) 18480 x≤x^(β-1)

end Step4PR333Expected.HistoricalCalibration
