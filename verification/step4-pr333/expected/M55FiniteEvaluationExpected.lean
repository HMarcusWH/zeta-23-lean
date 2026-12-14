import Mathlib

/-!
# Exact statement side for the M55 finite evaluation core

These propositions use only Mathlib and are frozen before compiling or repairing the
candidate bodies in this intake. The M55 report and the archive's statement-side file
supply the mathematical specifications. Where the report does not enumerate every
binder, the archived theorem headers fix the binder order. The phase and envelope
conditions are stated directly to avoid importing the candidate representations.
-/

open scoped BigOperators Pointwise

namespace M55FiniteEvaluationExpected

def PhaseMul : Prop :=
  ∀ (w v : ℂ), (w = 0 ∨ IsOfFinOrder w) → (v = 0 ∨ IsOfFinOrder v) →
    w * v = 0 ∨ IsOfFinOrder (w * v)

def PhaseNorm : Prop :=
  ∀ {F : Type*} [NormedField F] (σ : ℂ →+* F) (w : ℂ),
    (w = 0 ∨ IsOfFinOrder w) → ‖σ w‖ ≤ 1

def ScaledPhaseBound : Prop :=
  ∀ {F : Type*} [NormedField F] (σ : ℂ →+* F) (M w a : ℂ) (R : ℝ),
    (w = 0 ∨ IsOfFinOrder w) → ‖σ (M * a)‖ ≤ R → ‖σ (M * (w * a))‖ ≤ R

def FiniteArchBound : Prop :=
  ∀ {F : Type*} [NormedField F] {J : Type*} [Fintype J]
    (σ : ℂ →+* F) (M : ℂ) (a : J → ℂ) (R : ℝ),
    (∀ i, ‖σ (M * a i)‖ ≤ R) →
    ‖σ (M * ∑ i, a i)‖ ≤ (Fintype.card J : ℝ) * R

def FiniteUltraBound : Prop :=
  ∀ {F : Type*} [NormedField F], (∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖) →
    ∀ {J : Type*} (s : Finset J) (a : J → F) (R : ℝ),
      0 ≤ R → (∀ i ∈ s, ‖a i‖ ≤ R) → ‖∑ i ∈ s, a i‖ ≤ R

def FiniteLocalBound : Prop :=
  ∀ {F : Type*} [NormedField F] {J : Type*} [Fintype J]
    (σ : ℂ →+* F) (M : ℂ) (a : J → ℂ) (R : ℝ),
    (∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖) → 0 ≤ R →
    (∀ i, ‖σ (M * a i)‖ ≤ R) → ‖σ (M * ∑ i, a i)‖ ≤ R

def EnvelopePhase : Prop :=
  ∀ {I : Type*} (F : I → Type*) [∀ i, NormedField (F i)]
    (σ : ∀ i, ℂ →+* F i) (M : I → ℂ) (R : I → ℝ) (w a : ℂ),
    (w = 0 ∨ IsOfFinOrder w) →
    (∀ i, ‖σ i (M i * a)‖ ≤ R i) →
    ∀ i, ‖σ i (M i * (w * a))‖ ≤ R i

def UnpackSum : Prop :=
  ∀ (A : Set ℂ) (n : ℕ) (p : ℂ), p ∈ n • A →
    ∃ a : Fin n → ℂ, (∀ i, a i ∈ A) ∧ p = ∑ i, a i

def TraceJointBounds : Prop :=
  ∀ {I : Type*} (F : I → Type*) [∀ i, NormedField (F i)]
    (σ : ∀ i, ℂ →+* F i) (M : I → ℂ) (R : I → ℝ)
    (n : ℕ) (p : ℂ) (a : Fin n → ℂ),
    p = (∑ j, a j) →
    (∀ j i, ‖σ i (M i * a j)‖ ≤ R i) → (∀ i, 0 ≤ R i) →
    (∀ i, ‖σ i (M i * p)‖ ≤ (n : ℝ) * R i) ∧
    (∀ i, (∀ x y : F i, ‖x + y‖ ≤ max ‖x‖ ‖y‖) → ‖σ i (M i * p)‖ ≤ R i)

def OrderBudget : Prop :=
  ∀ (m : ℕ) (x : ℝ), 2 ≤ x → (m : ℝ)^2 ≤ 4 * x →
    2 * (m : ℝ)^2 + 8 * m + 2 ≤ 25 * x

def PaidArchCount : Prop :=
  ∀ (J n m : ℕ) (G B₀ B₁ H : ℝ),
    0 ≤ G → (J : ℝ) ≤ G^(n + 2 * m + 1) →
    H ≤ (J : ℝ) * (G^(2 * m + 1) * Real.sqrt B₀ * Real.sqrt B₁) →
    H ≤ G^(n + 4 * m + 2) * Real.sqrt B₀ * Real.sqrt B₁

def LogarithmicPrice : Prop :=
  ∀ (m : ℕ) (x b : ℝ), 2 ≤ x → (m : ℝ)^2 ≤ 4 * x →
    (Real.exp (x^99 * b^2))^(2 * m * m + 8 * m + 2) ≤ Real.exp (25 * x^100 * b^2)

end M55FiniteEvaluationExpected
