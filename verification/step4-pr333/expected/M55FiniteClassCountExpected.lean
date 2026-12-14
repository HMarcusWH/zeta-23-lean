import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-! Statement-only comparison for the finite class-count estimate in M55.
The counts are supplied as a family, with no imported candidate definitions. -/
open scoped BigOperators

namespace M55FiniteClassCountExpected

def ClassCountBound : Prop :=
  ∀ (m N n : ℕ) (C : Bool → ℕ → ℕ) (G : ℝ),
    0 ≤ G → (N : ℝ) ≤ G ^ n →
    (∀ z j, j ≤ m → (C z j : ℝ) ≤ G) →
      ((N * ∏ z : Bool, ∏ j ∈ Finset.range (m + (!z).toNat), C z j : ℕ) : ℝ) ≤
        G ^ (n + 2 * m + 1)

end M55FiniteClassCountExpected
