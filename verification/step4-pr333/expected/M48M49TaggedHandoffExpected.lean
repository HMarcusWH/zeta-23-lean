import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData

/-! Statement-only fixtures for the archived M48/M49 tagged receipts.
The actual normalization and period-generator span remain explicit inputs. -/
noncomputable section
open Finset Module Submodule LinearMap Real LevelPlaces.LevelForm Parameters Data Space
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped BigOperators

namespace Step4PR333Expected.M48M49TaggedHandoff

def LiteralNormalization : Prop :=
  ∀ {P : Parameters} (D : Data P),
    (∃ q : ℚ, 0 < q ∧
      ∃ B : D.G → D.ramifiedColumns →ₗ[ℂ] D.rows,
        B = (q : ℂ) • D.projectedPoincare ∧
        (∃ S ⊆ D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ,
          (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget)) ∧
        ∀ (t : Finset D.G) (n : ℕ) (y : Fin n → D.rows),
          (∀ i, y i ∈ Set.image2 (fun s φ => B s φ) (t : Set D.G) D.integralRamified) →
          D.IndexLe y (t.card*finrank ℂ D.Column*D.budget)) →
    Nonempty (M48Normalization D)

def ScaledRange : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ), 0 < q → ∀ s : D.G,
    (m48ScaledMap D q s).range = (D.projectedPoincare s).range

def ShortWitness : Prop :=
  ∀ {P : Parameters} (D : Data P),
    M48Normalization D → ∀ t : Finset D.G, Nonempty (M48ShortWitness D t)

def PrunedBudget : Prop :=
  ∀ {P : Parameters} (D : Data P) (t : Finset D.G) (w : M48ShortWitness D t),
    (w.basis.used.card : ℝ)*finrank ℂ D.Column*D.budget ≤
      ((min t.card w.basis.n : ℕ) : ℝ)*finrank ℂ D.Column*D.budget

def ExactShortOfWitness : Prop :=
  ∀ {P : Parameters} (D : Data P) (t : Finset D.G), M48ShortWitness D t →
    (t.card : ℝ)*finrank ℂ D.Column ≤ 5*D.rowDim*log (1+D.b^2) →
    (1-4/D.b^2)*D.rowDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) →
    ExactShort D

def ExactShortOfEnough : Prop :=
  ∀ {P : Parameters} (D : Data P), Nonempty (M48Normalization D) → ExactEnough D → ExactShort D

def OldCostOfStrong : Prop :=
  ∀ b c d cost : ℝ, 1000 ≤ b → 0 ≤ d → c ≤ 2*d →
    cost ≤ (80/19 : ℝ)*d*log b+c → cost ≤ 5*d*log (1+b^2)

def OldRankOfStrong : Prop :=
  ∀ b d n : ℝ, 1000 ≤ b → 0 ≤ d → (1-104/b^4)*d ≤ n → (1-4/b^2)*d ≤ n

def ExactShortOfPrefix : Prop :=
  ∀ {P : Parameters} (D : Data P), M48StrongPrefix D → ExactShort D

def MainHeightScale : Prop :=
  ∀ (P : Parameters) (D : Data P), |D.mainHeight| ≤ D.b^3

def PeriodGenerators {P : Parameters} (D : Data P) : Prop :=
  ∃ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2*D.m*D.m) (c ·) ∧
    span ℂ {y : D.principalForms (D.spaceY 0) |
      (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
        (c ϑ/c 1 : ℂ) • D.iotaAtLevel ϑ y ∈ integralForms (l:=l) ι) ∧
      ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ (D.ι .one y).1 g) ≤
        exp (D.x₁^2*D.b^2)} = ⊤

def CompletionOfPrefix : Prop :=
  ∀ {P : Parameters} (D : Data P) (p : M48StrongPrefix D), PeriodGenerators D →
    Nonempty (M49FixedCompletion D p.w.basis.n p.w.basis.y (m49PrefixV D p) (m49PrefixDelta D p))

def TaggedReceipt : Prop :=
  ∀ {P : Parameters} (D : Data P), Nonempty (M48StrongPrefix D) → PeriodGenerators D →
    Nonempty (M49TaggedReceipt D)

def TaggedBudget : Prop :=
  ∀ {P : Parameters} (D : Data P) (r : M49TaggedReceipt D),
    (2*(D.rowDim : ℝ)+r.prefix.w.basis.n)*(D.logB*D.budget)+2*m49PrefixDelta D r.prefix+
      (r.completion.k : ℝ)*(D.b^3/4-D.mainHeight) ≤
    (23/2 : ℝ)*(r.prefix.w.basis.n : ℝ)*(D.logB*D.budget)

def TaggedRemainder : Prop :=
  ∀ {P : Parameters} (D : Data P), M49TaggedReceipt D →
    D.m*D.remainder ≤ (23/2 : ℝ)*(D.logB*D.budget)

end Step4PR333Expected.M48M49TaggedHandoff
