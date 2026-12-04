import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Mul

/-! Independently stated finite arithmetic obligations from ST31, §2.2. -/

namespace Step4PR333Expected.ST31WeylDenominator

open scoped BigOperators

def DivideScaledIdentity.{u} : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
    (G F : Matrix I I ℤ) (d h : ℤ), d ≠ 0 →
    G * F = h • (1 : Matrix I I ℤ) → (∀ i j, d ∣ F i j) →
    d ∣ h ∧ ∃ Q : Matrix I I ℤ, G * Q = (h / d) • (1 : Matrix I I ℤ)

def WeightedFockScale.{u, v} : Prop :=
  ∀ {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] (G : Matrix I I ℤ) (weight : A → ℤ) (c : I → A → ℤ) (d h : ℤ),
    d ≠ 0 → (∀ a, d ∣ weight a) →
    G * (Matrix.of fun i j ↦ ∑ a, weight a * c i a * c j a) =
      h • (1 : Matrix I I ℤ) →
    d ∣ h ∧ ∃ Q : Matrix I I ℤ, G * Q = (h / d) • (1 : Matrix I I ℤ)

end Step4PR333Expected.ST31WeylDenominator
