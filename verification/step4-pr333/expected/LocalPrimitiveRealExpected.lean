import Zeta23.Step4Compression.Native.S5Prefix.Targets

open Zeta23.Step4Compression.Native.S5

namespace Step4PR333Expected.LocalPrimitiveReal

def S504dReal : Prop :=
  ∀ (j : ℕ), 1 ≤ j →
    (RiemannHypothesis ↔
      ∀ (ε : ℝ), 0 < ε → ∀ B : ℝ,
        ∃ X ≥ B, admissibleX X ∧ localQuotient j X ≤ Real.rpow X ε)

end Step4PR333Expected.LocalPrimitiveReal
