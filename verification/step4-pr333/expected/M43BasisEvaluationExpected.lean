import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CommonBasisCore

/-! The common basis evaluates to the prescribed actual copy vector.
The basis constructor predates this fixture and the evaluation proof
is absent from its imports. -/

open Module Submodule
open scoped InnerProductSpace BigOperators

namespace Step4PR333Expected.M43BasisEvaluation

open Zeta23Arithmetic.Research.Step4Compression.Continuation

def BasisEvaluation : Prop :=
  ∀ {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {F : J → Submodule ℂ W} {act : ∀ j, G →* End ℂ (F j)}
    (partition : M43Grouping F act)
    (orthogonal : ∀ j k, j ≠ k → F j ≤ (F k)ᗮ) (spans : (⨆ j, F j) = ⊤)
    (a : M43Labels partition),
    m43Basis partition orthogonal spans a = m43Vector partition a

end Step4PR333Expected.M43BasisEvaluation
