import Mathlib

/-! Trusted definitions for the initial Step 4 challenges. No proof of an
arithmetic supplier is provided by this file. -/
namespace Zeta23.Step4Compression.Common

open scoped BigOperators

noncomputable section

def primeCountBelow (G : Set Nat.Primes) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range (X + 1)).filter
    (fun n => ∃ p : Nat.Primes, (p : ℕ) = n ∧ p ∈ G)).card

def CountRich (G : Set Nat.Primes) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ B : ℕ,
    ∃ X : ℕ, max B 2 ≤ X ∧ (X : ℝ) ^ (1 - ε) ≤ primeCountBelow G X

def PowerSavingCount (G : Set Nat.Primes) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ,
    ∀ X ≥ X₀, (primeCountBelow G X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

def «prefix» (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, a i

def logRate (D : ℝ → ℝ) (T : ℝ) : ℝ := Real.log (1 + D T) / T

def causalGreenOne (s : ℝ) : ℝ :=
  if 0 ≤ s then Real.exp (s / 2) - Real.exp (-s / 2) else 0

def balancedResidualAt (R_M R_1 : ℝ → ℝ) (C s x : ℝ) : Prop :=
  let t := (10 ^ 6 : ℝ) * Real.log x
  ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp t ∧
    ∀ u : ℝ, t ≤ u → u ≤ t ^ 2 →
      R_M x - R_M (Real.exp u) + A * R_1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)

end
end Zeta23.Step4Compression.Common
