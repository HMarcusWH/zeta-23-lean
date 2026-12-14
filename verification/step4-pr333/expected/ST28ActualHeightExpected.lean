import Zeta23Arithmetic.New.Heights.Heights
import Mathlib.NumberTheory.Padics.Complex

/-! Independent source statements from ST28 §3 and equations (28.1)–(28.2). -/

open scoped BigOperators

namespace Step4PR333Expected.ST28ActualHeight

def RootDivision : Prop :=
  ∀ (X Y : PrimePadicIso → ℂ) (k : ℕ) (C : ℝ),
    0 < k → (∀ ι, X ι ^ k = Y ι) → HeightLe C Y → HeightLe (C / k) X

def LabelledNormalizer : Prop :=
  ∀ {A : Type*} (s : Finset A) (k : ℕ) (γ : A → PrimePadicIso → ℂ)
    (g : A → ℝ), 0 < k →
    (∀ a ∈ s, ∀ ι, γ a ι ≠ 0) →
    (∀ a ∈ s, HeightLe (g a) (fun ι ↦ (Complex.ofReal (‖γ a ι‖ ^ 2))⁻¹)) →
    ∃ Γ : PrimePadicIso → ℂ,
      (∀ ι, Γ ι ≠ 0) ∧
      (∀ ι, Γ ι ^ k = ∏ a ∈ s, γ a ι) ∧
      HeightLe ((∑ a ∈ s, g a) / k) (fun ι ↦ (Complex.ofReal (‖Γ ι‖ ^ 2))⁻¹) ∧
      ∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]), ‖j (Γ ι)‖ ^ k = ∏ a ∈ s, ‖j (γ a ι)‖

end Step4PR333Expected.ST28ActualHeight
