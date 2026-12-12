import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The witness statement in ST28, §3, with the normed local fields and
embeddings left as parameters. -/

namespace Step4PR333Expected.ST28HeightRoot

open Filter
open scoped BigOperators

def WitnessRoot.{u, v} : Prop :=
  ∀ {I : Type u} (K : I → Type v) [∀ i, NormedField (K i)]
    (p : I → ℕ) (f : ∀ i, ℂ →+* K i) (X Y : I → ℂ) (k : ℕ) (C : ℝ),
    0 < k → (∀ i, X i ^ k = Y i) →
    (∃ (H : ℂ) (α : ℝ) (e : ℕ → ℝ), H ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ Real.exp α) ∧
      (∀ i, ‖f i (H * Y i)‖ ≤ Real.exp (e (p i))) ∧
      ∀ᶠ M : ℕ in atTop, α + ∑ l ∈ Finset.range M with l.Prime, e l ≤ C) →
    ∃ (R : ℂ) (β : ℝ) (a : ℕ → ℝ), R ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ R‖ ≤ Real.exp β) ∧
      (∀ i, ‖f i (R * X i)‖ ≤ Real.exp (a (p i))) ∧
      ∀ᶠ M : ℕ in atTop, β + ∑ l ∈ Finset.range M with l.Prime, a l ≤ C / k

end Step4PR333Expected.ST28HeightRoot
