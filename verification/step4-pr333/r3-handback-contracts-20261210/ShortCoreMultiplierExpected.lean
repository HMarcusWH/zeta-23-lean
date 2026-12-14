import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ShortWitness

/-!
PROPOSED independent literal targets for the R3-03 short-core follow-up.
No proof body or candidate module is imported. These are propositions for
review, not theorem declarations, compiled roots, or an arithmetic supplier.
The definitions bind the actual original carrier and do not assume shallow
rank. The peer translate-invariance interface is deliberately not imported.
-/

noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R3S34PlusShortCoreExpected

def short_core_spans_expected : Prop :=
  ∀ (P : Parameters) (D : Data P),
    Submodule.span ℂ {φ : D.ramifiedColumns |
      IsShort ((4 : ℝ)^D.f *
        (Space.shortBasisConst D.E (D.X 0) D.cycloConductor : ℝ)^
          (6 * (D.f * (D.k + D.a)))) φ.1.1} = ⊤

def short_core_log_room_expected : Prop :=
  ∀ (P : Parameters) (D : Data P),
    Real.log ((4 : ℝ)^D.f *
      (Space.shortBasisConst D.E (D.X 0) D.cycloConductor : ℝ)^
        (6 * (D.f * (D.k + D.a)))) ≤ D.budget / 2

def short_nat_smul_expected : Prop :=
  ∀ (P : Parameters) (D : Data P) (B : ℝ) (φ : D.ramifiedColumns) (c : ℕ),
    IsShort B φ.1.1 →
      IsShort ((c : ℝ)^2 * B) (((c : ℂ) • φ).1.1)

def hybrid_norm_of_original_short_expected : Prop :=
  ∀ (P : Parameters) (D : Data P) (q : ℚ), 0 < q →
    Real.log q + Real.log P.d ≤
      ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        (D.retainedScaleExponent l : ℝ) * Real.log l →
    ∀ (φ : D.ramifiedColumns), IsShort D.budget.exp φ.1.1 →
      ∀ (s : D.G) (σ : ℂ ≃+* ℂ),
        (D.Θ 1 (m48ScaledMap D q s φ)).normSqAt σ ≤
          Real.exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*Real.log P.d)

def integer_multiplier_clearance_iff_expected : Prop :=
  ∀ (P : Parameters) (D : Data P) (q : ℚ) (s : D.G)
    (φ : D.ramifiedColumns) (p : ℕ) [Fact p.Prime] (c : ℕ), 0 < c →
    ∀ k : ℕ,
      (∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^k •
          m48ScaledMap D q s ((c : ℂ) • φ)) ∈ integralForms ι) ↔
      (∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^(k + c.factorization p) •
          m48ScaledMap D q s φ) ∈ integralForms ι)

end R3S34PlusShortCoreExpected
