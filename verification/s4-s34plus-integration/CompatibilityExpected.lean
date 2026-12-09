import Zeta23.Step4Compression.Common.ValuationPivotMatrix

/-!
Independently authored expected propositions for preservation of the three
S34+ quotient-pivot interfaces in a separate compatibility module.

Authoring source: immutable S34+ public theorem signatures at
5c2bedcac9f6da8b2fe895edd69c863be80a855d, quotient module Git blob
6c29a006068cd2e38242b7ee3a28f2dbc7a8ccd5, reviewed against the canonical
S4 signatures at 96c39f44c2f1d47597b4b5fabca9bf1590cc864f.

This file imports only the pre-existing pivot-matrix module. It neither
imports the proposed compatibility module nor refers to candidate theorem
constants or candidate-defined expected right-hand sides. Freeze these
bytes before implementing the compatibility proof module. Elaboration and
exact-type comparison remain separate validation obligations.
-/

noncomputable section
open Finset Submodule
open scoped BigOperators

universe uO uK uV uGamma uI

namespace Step4S4S34PlusIntegrationExpected

/-- Ring-only extraction: no field, valuation or finite universe premise. -/
def IrredundantSpanModulo : Prop :=
  ∀ {O : Type uO} {V : Type uV} {I : Type uI}
    [CommRing O] [AddCommGroup V] [Module O V] [DecidableEq I]
    (y : I → V) (N : Submodule O V) (s : Finset I),
    ∃ t ⊆ s,
      (∀ i ∈ s, y i ∈ span O (y '' (t : Set I)) ⊔ N) ∧
      ∀ i ∈ t, y i ∉
        span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N

/-- The arbitrary supplied irredundant subfamily is field-independent. -/
def IndependentOfIrredundantSpanModulo : Prop :=
  ∀ {K : Type uK} {V : Type uV} {Gamma : Type uGamma} {I : Type uI}
    [Field K] [AddCommGroup V] [Module K V] [LinearOrder Gamma]
    [DecidableEq I]
    (O : Subring K) (v : K → Gamma)
    (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) (t : Finset I),
    (∀ i ∈ t, y i ∉
      span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) →
    LinearIndependent K (fun i : t => y i)

/-- The historical S34+ conjunction order, on the full original row type. -/
def IrredundantQuotientPivotMatrix : Prop :=
  ∀ {K : Type uK} {V : Type uV} {Gamma : Type uGamma} {I : Type uI}
    [Field K] [AddCommGroup V] [Module K V] [LinearOrder Gamma]
    [Fintype I] [DecidableEq I]
    (O : Subring K) (v : K → Gamma)
    (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V),
    ∃ t : Finset I,
      (∀ i ∈ t, y i ∉
        span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      (∀ i ∈ t, y i ∉ N) ∧
      LinearIndependent K (fun i : t => y i) ∧
      ∀ b : t → O, (∀ i : t, b i • y i ∈ N) →
        ∃ A : Matrix I I O,
          A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N

end Step4S4S34PlusIntegrationExpected
