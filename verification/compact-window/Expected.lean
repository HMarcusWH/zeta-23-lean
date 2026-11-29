import Zeta23.RHReference.CompactWindowAdapter
import Zeta23.RHReference.CompactDisplacementAdapter

open Filter Zeta23.OPICARound6.PrimeDeficit Zeta23.OPICATerminal
open Zeta23.RHReference

example : ∀ {t : ℝ}, 0 < t → ∀ᶠ x : ℝ in atTop, literalG x ≤ x ^ (1 / 2 + t) :=
  compact_literal_eventual_upper

example : DirectArithmeticWindowSupply := compact_literal_windows

example : ∀ {κ C : ℝ}, 0 ≤ κ → CofinalWindowEnergyUpper κ C → displacement ≤ κ / 3 :=
  displacement_le_of_cofinal_energy_upper

example : RiemannHypothesis := riemannHypothesis_compact_windows
example : RiemannHypothesis := riemannHypothesis_compact_displacement

#print axioms riemannHypothesis_compact_windows
#print axioms riemannHypothesis_compact_displacement
