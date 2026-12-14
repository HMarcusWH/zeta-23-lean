import Mathlib.Algebra.Module.Submodule.Pointwise

/-! Literal expectation frozen before the R3 truncated-image candidate.
This is scalar module arithmetic, without a discrete valuation assumption. -/
open scoped Pointwise

namespace R3B051B052Expected

def truncatedImage : Prop :=
  ∀ {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (A B : Submodule R V) (p : R) {a j : ℕ}, a ≤ j →
    ∀ x ∈ B ⊔ p ^ a • A, p ^ (j - a) • x ∈ B ⊔ p ^ j • A

end R3B051B052Expected
