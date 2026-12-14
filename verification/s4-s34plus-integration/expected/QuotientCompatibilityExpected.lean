import Zeta23.Step4Compression.Common.ValuationPivotMatrix

/-!
Independent literal interfaces for the S34+ generic compatibility layer.
These propositions are transcribed from the 9 December S34+ review interface,
before the new consolidation compatibility proof bodies are introduced.
The only project import is the pre-existing scalar pivot-matrix dependency;
this fixture imports neither the canonical quotient-pivot candidate nor the
new compatibility module, and none of its right-hand sides names a candidate.

The ring-only extraction interface must retain its weaker assumptions. The
standalone independence interface must remain separately available. The final
interface deliberately keeps the original S34+ conjunction order:
irredundancy, nonintegrality, independence, then the all-row matrix receiver.
No proof of any of these propositions is supplied by this fixture.
-/

noncomputable section
open Finset Submodule Module
open scoped BigOperators

namespace S4S34PlusIntegrationExpected.QuotientCompatibility

universe uO uK uV uGamma uI

def Extraction : Prop :=
  ∀ {O : Type uO} {V : Type uV} {I : Type uI} [CommRing O]
    [AddCommGroup V] [Module O V] [DecidableEq I]
    (y : I → V) (N : Submodule O V) (s : Finset I),
    ∃ t ⊆ s,
      (∀ i ∈ s, y i ∈ span O (y '' (t : Set I)) ⊔ N) ∧
      ∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N

def Independence : Prop :=
  ∀ {K : Type uK} {V : Type uV} {Γ : Type uGamma} {I : Type uI} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Γ] [DecidableEq I]
    (O : Subring K) (v : K → Γ)
    (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) (t : Finset I)
    (hirr : ∀ i ∈ t,
      y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N),
    LinearIndependent K (fun i : t => y i)

def ScalarMatrix : Prop :=
  ∀ {K : Type uK} {V : Type uV} {Γ : Type uGamma} {I : Type uI} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Γ] [Fintype I] [DecidableEq I]
    (O : Subring K) (v : K → Γ)
    (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V),
    ∃ t : Finset I,
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      ∀ b : t → O, (∀ i : t, b i • y i ∈ N) →
        ∃ A : Matrix I I O,
          A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N

end S4S34PlusIntegrationExpected.QuotientCompatibility
