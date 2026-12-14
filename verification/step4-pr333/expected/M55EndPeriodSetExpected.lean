import Zeta23Arithmetic.New.Exchange.GridFirstColumns

/-! Statement-only comparison fixture derived from the M55 archive report.
The archive bodies predate this fixture. It imports the retained arithmetic
interface and does not import either candidate proof or its generic support. -/
open Finset Fintype Matrix Data Parameters Space LevelPlaces Pointwise
open scoped BigOperators

namespace M55EndPeriodSetExpected

def Labelled : Prop :=
  ∀ {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {n} {Λ : GridDatum ϑ},
    ∀ (_ : IsTidy n (D.path D.m) Λ) {y}, FixedByEndLevels ϑ y →
    ∀ (S : ∀ _ _, _ → _ → Prop) (A : Set ℂ)
      (X : Type) (W : Finset X) (c : X → ℂ) (s : X → EdgeTuple ϑ),
      (∀ f, Λ f = ∑ x ∈ W, c x * f (s x)) →
      (∀ x z, ∀ j < D.m, ∀ g h v, S z j g v →
        S z _ h ((endKernel ϑ z j).jetMatrix
          ((endKernel ϑ z j).ω (g, h) (@endDatum _ D ϑ x z j)) v)) →
      (∀ z g, S z 0 g ((D.endToAlgForm z (y z)).1 g)) →
      (∀ x ∈ W, ∀ {g v' v}, S _ _ g v' → S _ _ (endBlockPoint ϑ g) v →
        c x * D.endPairing v' v ∈ A) →
      endPeriod Λ y ∈ (W.card * ∏ z, ∏ j ∈ range (D.m + (!z).toNat),
        Nat.card (StdClasses (endLevel ϑ z j))) • A

def PhaseClosed : Prop :=
  ∀ {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {n} {Λ : GridDatum ϑ},
    ∀ (_ : IsTidy n (D.path D.m) Λ) {y}, FixedByEndLevels ϑ y →
    ∀ (S : ∀ _ _, _ → _ → Prop) (A : Set ℂ),
      (∀ x z, ∀ j < D.m, ∀ g h v, S z j g v →
        S z _ h ((endKernel ϑ z j).jetMatrix
          ((endKernel ϑ z j).ω (g, h) (@endDatum _ D ϑ x z j)) v)) →
      (∀ z g, S z 0 g ((D.endToAlgForm z (y z)).1 g)) →
      (∀ {g v' v}, S _ _ g v' → S _ _ (endBlockPoint ϑ g) v →
        D.endPairing v' v ∈ A) →
      (∀ w a : ℂ, (w = 0 ∨ IsOfFinOrder w) → a ∈ A → w * a ∈ A) →
      ∃ N ≤ tupleBound ϑ ^ n, endPeriod Λ y ∈ (N * ∏ z,
        ∏ j ∈ range (D.m + (!z).toNat), Nat.card (StdClasses (endLevel ϑ z j))) • A

end M55EndPeriodSetExpected
