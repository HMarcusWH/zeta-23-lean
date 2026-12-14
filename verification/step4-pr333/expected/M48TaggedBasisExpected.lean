import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48TaggedBasisData

/-! Propositions for the complex-vector-space span identity and tagged basis
in §2 of the M48 report. The shared structure specifies the witness fields. -/

namespace M48TaggedBasisExpected

open Submodule Zeta23Arithmetic.Research.Step4Compression.Continuation

def SpanTranslates.{uI, uC, uW} : Prop :=
  ∀ {I : Type uI} {C : Type uC} {W : Type uW}
    [AddCommGroup C] [Module ℂ C] [Module.Finite ℂ C]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (B : I → C →ₗ[ℂ] W) (t : Finset I) (S : Set C),
    span ℂ S = ⊤ →
      span ℂ (Set.image2 (fun s x => B s x) (t : Set I) S) =
        ⨆ s ∈ t, (B s).range

def TaggedBasisExists.{uI, uC, uW} : Prop :=
  ∀ {I : Type uI} {C : Type uC} {W : Type uW}
    [AddCommGroup C] [Module ℂ C] [Module.Finite ℂ C]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (B : I → C →ₗ[ℂ] W) (t : Finset I) (S : Set C),
    span ℂ S = ⊤ → Nonempty (M48TaggedBasis B S t)

end M48TaggedBasisExpected
