import Zeta23Arithmetic.New.Exchange.GridFirstColumns
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55FiniteEvaluationCore

/-! Definitions from the M55 universal end-trace archive. Splitting the types
out allows actual-state statements to be frozen before admitting proof bodies. -/

noncomputable section
open Finset Fintype Function Matrix Space Pointwise
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P) (ϑ : D.MFoldTwist)

abbrev M55StagePredicate := ∀ (z : Bool) (j : ℕ),
  Gf D.E (D.EndIndex z j) → (WeylIndex (D.EndIndex z j) (D.endWeightData z).1 → ℂ) → Prop

/-- Seeds and all permitted transitions, not only the selected tuple. -/
def M55Invariant (y : ∀ z : Bool, D.GridForm z 0 D.m) (S : D.M55StagePredicate) : Prop :=
  (∀ z g, S z 0 g ((D.endToAlgForm z (y z)).1 g)) ∧
  (∀ x z, ∀ j < D.m, ∀ g h v, S z j g v →
    S z _ h ((endKernel ϑ z j).jetMatrix ((endKernel ϑ z j).ω (g,h)
      (@endDatum _ D ϑ x z j)) v))

/-- Intersection of all actual admissible stage invariants. No choice of
embedding, integral denominator or norm test occurs in this definition. -/
def M55Reach (y : ∀ z : Bool, D.GridForm z 0 D.m) : D.M55StagePredicate :=
  fun z j g v => ∀ S : D.M55StagePredicate, D.M55Invariant ϑ y S → S z j g v

/-- Every finite summand is a phase times one reachable actual terminal pairing. -/
def M55TerminalSet (y : ∀ z : Bool, D.GridForm z 0 D.m) : Set ℂ :=
  {a | ∃ g v' v, ∃ w : ℂ, D.M55Reach ϑ y false D.m g v' ∧
    D.M55Reach ϑ y true D.m (endBlockPoint ϑ g) v ∧ M55Phase w ∧
    a = w * D.endPairing v' v}

def M55TermCount (N : ℕ) : ℕ := N * ∏ z,
  ∏ j ∈ range (D.m + (!z).toNat), .card (StdClasses (endLevel ϑ z j))

def M55ActualTrace {n : ℕ} (Λ : GridDatum ϑ) (y : ∀ z : Bool, D.GridForm z 0 D.m) : Prop :=
  ∃ N ≤ tupleBound ϑ ^ n, ∃ a : Fin (D.M55TermCount ϑ N) → ℂ,
    (∀ i, a i ∈ D.M55TerminalSet ϑ y) ∧ endPeriod Λ y = ∑ i, a i

/-- The selected support and coefficients are retained, and every term uses
an actual support coefficient. This is not yet a full per-tuple path log:
the two terminal states have universal stage reachability, rather than a
recorded joint chain of coset representatives for the named tuple. -/
def M55LabelledTrace {n : ℕ} (Λ : GridDatum ϑ) (y : ∀ z : Bool, D.GridForm z 0 D.m) : Prop :=
  ∃ (X : Type) (W : Finset X) (c : X → ℂ) (s : X → EdgeTuple ϑ),
    W.card ≤ tupleBound ϑ ^ n ∧
    (∀ x, c x ≠ 0 → IsOfFinOrder (c x) ∧ LeftInvOnMuEdges (s x) (D.path D.m)) ∧
    (∀ f, Λ f = ∑ x ∈ W, c x * f (s x)) ∧
    ∃ a : Fin (D.M55TermCount ϑ W.card) → ℂ,
      (∀ i, ∃ x ∈ W, ∃ g v' v, D.M55Reach ϑ y false D.m g v' ∧
        D.M55Reach ϑ y true D.m (endBlockPoint ϑ g) v ∧ a i = c x * D.endPairing v' v) ∧
      endPeriod Λ y = ∑ i, a i

end Data
