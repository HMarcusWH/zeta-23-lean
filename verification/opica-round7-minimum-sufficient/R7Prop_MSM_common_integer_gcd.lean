import R7MSM_GenericDefinitions

noncomputable section
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted Set Filter BigOperators OPICAMSM
namespace OPICAMSM.ResearchTargets

def common_integer_gcd : Prop :=
  ∀ p p' a b : ℕ, Nat.Prime p → Nat.Prime p' → p ≠ p' → 0 < a → 0 < b → ∀ s : ℕ → ℕ, (∀ l, Nat.Prime l → l ≠ p → s l ≤ 2*a.factorization l) → (∀ l, Nat.Prime l → l ≠ p' → s l ≤ 2*b.factorization l) → let D := gcdBound p p' a b; D ∣ a*b ∧ (∀ l, Nat.Prime l → s l ≤ 2*D.factorization l) ∧ ∀ F : Finset ℕ, (∀ l ∈ F, Nat.Prime l) → (∑ l ∈ F, Real.log (l:ℝ)*(s l:ℝ)) ≤ 2*Real.log (D:ℝ) ∧ 2*Real.log (D:ℝ) ≤ 2*(Real.log (a:ℝ)+Real.log (b:ℝ))

end OPICAMSM.ResearchTargets
