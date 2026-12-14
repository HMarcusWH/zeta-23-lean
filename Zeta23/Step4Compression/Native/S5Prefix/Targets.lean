import Zeta23.Step4Compression.Native.S5.Targets

/-! Signed prefix quantities on the same long-divisor domain. These are open
research targets, not a transfer from a different rough-prime observable. -/
namespace Zeta23.Step4Compression.Native.S5Prefix
open Zeta23.Step4Compression.Native.S5 Zeta23.OPICATerminal
open scoped BigOperators ArithmeticFunction.Moebius
noncomputable section

def cofactorCutoff (α X : ℝ) : ℕ := Nat.floor (X / ((cutoff α X + 1 : ℕ) : ℝ))

def lowerCutoff (α X : ℝ) (k : ℕ) : ℝ :=
  max (cutoff α X : ℝ) (firstScale X / k)

def signedPrefix (L : ℝ) (u : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (Nat.floor L + 1) u, (ArithmeticFunction.moebius m : ℝ)

def prefixMax (α X : ℝ) (k : ℕ) : ℝ :=
  sSup (insert 0 {a : ℝ | ∃ u : ℕ, lowerCutoff α X k ≤ u ∧
    (u : ℝ) ≤ X / k ∧ a = |signedPrefix (lowerCutoff α X k) u|})

def normalizedPrefix (α X : ℝ) (k : ℕ) : ℝ :=
  prefixMax α X k / Real.sqrt (lowerCutoff α X k)

def prefixQuad (α X : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (cofactorCutoff α X), (normalizedPrefix α X k)^2

def prefixMaxAll (α X : ℝ) : ℝ :=
  sSup (insert 0 {a : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ cofactorCutoff α X ∧
    a = normalizedPrefix α X k})

def quadContraction (j : ℕ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ X : ℝ, B ≤ X ∧ admissibleX X ∧
    Real.log (1 + prefixQuad (standardAlpha j) X) / (2 * Real.log X) ≤
      θ * displacement + ε

def maxContraction (α θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ X : ℝ, B ≤ X ∧ admissibleX X ∧
    Real.log (1 + prefixMaxAll α X) / Real.log X ≤ θ * displacement + ε

def independent_signed_prefix_supplier_target : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ quadContraction j θ

def independent_signed_prefix_supplier_max_standard_target : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ J : ℕ,
    ∃ j : ℕ, max 1 J ≤ j ∧ maxContraction (standardAlpha j) θ

def independent_signed_prefix_supplier_max_all_alpha_target : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ J : ℕ,
    ∃ j : ℕ, max 1 J ≤ j ∧ ∀ α : ℝ, 0 < α → α < 1 → maxContraction α θ

end
end Zeta23.Step4Compression.Native.S5Prefix
