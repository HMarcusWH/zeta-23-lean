import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35MetricCoreDefs

/-! Statement-only fixtures for the archived M35 conditional ordered-product
and metric estimates, using the prior exact operator and scalar products. -/
noncomputable section
open Module
open scoped InnerProductSpace
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M35MetricCore
universe u v

def OneSubPow : Prop :=
  ∀ (n : ℕ) (e : ℝ), 0 ≤ e → e ≤ 1 → 1 - (n : ℝ) * e ≤ (1 - e) ^ n

def ProductErrorPrice : Prop :=
  ∀ (n : ℕ) (e : ℝ), 0 ≤ e → e ≤ 1 → (n : ℝ) * e ≤ 1 / 200 →
    (1 + e) ^ n - 1 ≤ (1 / 199 : ℝ)

def OrderedPerturbation : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (S : ℕ → End ℂ W) (c : ℕ → ℂ) (e : ℝ), 0 ≤ e → ∀ (n i : ℕ),
    (∀ j, i ≤ j → j < i + n → ∀ x : W,
      ‖S j x - c j • x‖ ≤ ‖c j‖ * e * ‖x‖) → ∀ x : W,
    ‖m33OrderedGram S n i x‖ ≤ ‖m35OrderedScalar c n i‖ * (1 + e) ^ n * ‖x‖ ∧
    ‖m33OrderedGram S n i x - m35OrderedScalar c n i • x‖ ≤
      ‖m35OrderedScalar c n i‖ * ((1 + e) ^ n - 1) * ‖x‖

def PairingError : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : End ℂ W) (C : ℂ) (e : ℝ),
    (∀ y : W, ‖A y - C • y‖ ≤ ‖C‖ * e * ‖y‖) → ∀ x y : W,
    ‖⟪x, A y⟫_ℂ - C * ⟪x, y⟫_ℂ‖ ≤ ‖C‖ * e * ‖x‖ * ‖y‖

def NormPrice : Prop :=
  ∀ (a b : ℂ) (t : ℝ), ‖a - b‖ ≤ t → ‖b‖ - t ≤ ‖a‖ ∧ ‖a‖ ≤ ‖b‖ + t

def PositiveMetricOfPairing : Prop :=
  ∀ {W : Type u} {V : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : W →ₗ[ℂ] V) (C : ℂ) (e : ℝ),
    (∀ x : W, ‖⟪T x, T x⟫_ℂ - C * ⟪x, x⟫_ℂ‖ ≤ ‖C‖ * e * ‖x‖ ^ 2) →
    ∀ x : W, (1 - e) * ‖C‖ * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 ∧
      ‖T x‖ ^ 2 ≤ (1 + e) * ‖C‖ * ‖x‖ ^ 2

def PositiveScale : Prop :=
  ∀ {W : Type u} {V : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : W →ₗ[ℂ] V), Function.Injective T →
    ∀ C : ℂ,
    (∀ x : W, (198 / 199 : ℝ) * ‖C‖ * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 ∧
      ‖T x‖ ^ 2 ≤ (200 / 199 : ℝ) * ‖C‖ * ‖x‖ ^ 2) →
    ∃ t : ℝ, 0 < t ∧ ∀ x : W, (198 / 199 : ℝ) * t * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 ∧
      ‖T x‖ ^ 2 ≤ (200 / 199 : ℝ) * t * ‖x‖ ^ 2

end Step4PR333Expected.M35MetricCore
