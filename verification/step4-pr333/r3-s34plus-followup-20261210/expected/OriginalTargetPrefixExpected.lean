import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix

/-!
R3-03 follow-up: literal expectations authored before the candidate body.
The original canonical short carrier, one rational scale, one translate
set, and one finite column generating pool are preserved. No arithmetic
index, filtered rank, or proof acceptance is assumed or concluded here.
-/
noncomputable section
open Finset Module LinearMap Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R3S34FollowupExpected.OriginalTargetPrefix

def OriginalShortNorm : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ) (hq : 0 < q)
    (hlog : log q + log P.d ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      (D.retainedScaleExponent l : ℝ) * log l)
    (φ : D.ramifiedColumns) (hφ : IsShort D.budget.exp φ.1.1)
    (s : D.G) (σ : ℂ ≃+* ℂ),
    (D.Θ 1 (m48ScaledMap D q s φ)).normSqAt σ ≤
      exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)

def FixedOriginalTargetPrefix : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ) (hq : 0 < q)
    (hlog : log q + log P.d ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      (D.retainedScaleExponent l : ℝ) * log l)
    (hscale : ∀ l [Fact l.Prime],
      ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l)
    (t : Finset D.G)
    (hcount : (t.card : ℝ) * finrank ℂ D.Column ≤
      5 * D.rowDim * log (1+D.b^2))
    (hnear : (1-4/D.b^2)*D.rowDim ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)),
    ∃ (m : ℕ) (a : Fin m → D.ramifiedColumns) (w : M48SelectedPrefix D),
      m = finrank ℂ D.ramifiedColumns ∧
      (∀ j, IsShort D.budget.exp (a j).1.1) ∧
      span ℂ (Set.range a) = ⊤ ∧ LinearIndependent ℂ a ∧
      w.q = q ∧ w.t = t ∧ w.n = Nat.ceil ((1-4/D.b^2)*D.rowDim) ∧
      (∀ i, ∃ s ∈ t, ∃ j, w.y i = m48ScaledMap D q s (a j)) ∧
      (∀ i (σ : ℂ ≃+* ℂ), (D.Θ 1 (w.y i)).normSqAt σ ≤
        exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)) ∧
      (∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
        exp (w.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)))

def OriginalTargetPrefixExists : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ (m : ℕ) (a : Fin m → D.ramifiedColumns) (w : M48SelectedPrefix D),
      m = finrank ℂ D.ramifiedColumns ∧
      (∀ j, IsShort D.budget.exp (a j).1.1) ∧
      span ℂ (Set.range a) = ⊤ ∧ LinearIndependent ℂ a ∧
      w.n = Nat.ceil ((1-4/D.b^2)*D.rowDim) ∧
      (∀ i, ∃ s ∈ w.t, ∃ j, w.y i = m48ScaledMap D w.q s (a j)) ∧
      (∀ i (σ : ℂ ≃+* ℂ), (D.Θ 1 (w.y i)).normSqAt σ ≤
        exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)) ∧
      (∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
        exp (w.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)))

end R3S34FollowupExpected.OriginalTargetPrefix
