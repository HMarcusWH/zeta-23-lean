import Zeta23.Step4Compression.Native.RoughSurvivor.MaskDefinitions

/- Literal supplemental comparisons reconstructed after the research originals.
   Only pre-existing definitions are imported. These targets confer no admission. -/

noncomputable section
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Zeta23.Step4Compression.Native.RoughSurvivor

namespace LocalFiltersExpected

def literalAllowed (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → P p

def literalMask (P : ℕ → Prop) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if literalAllowed P n then f n else 0, by simp⟩

def smooth_mul_moebius : Prop :=
  ∀ P : ℕ → Prop,
    literalMask P (ζ : ArithmeticFunction ℤ) * μ = literalMask (fun p ↦ ¬ P p) μ

def cutoff_divisor_identity : Prop :=
  ∀ Q n : ℕ, (∑ d ∈ n.divisors.filter (literalAllowed (fun p ↦ p ≤ Q)), μ (n / d)) =
    if (∀ p : ℕ, p.Prime → p ∣ n → Q < p) then μ n else 0

def roughMobius_eq_smooth_divisor_sum : Prop :=
  ∀ y n : ℕ, roughMobius y n =
    ((∑ d ∈ n.divisors.filter (smoothLabel y), ArithmeticFunction.moebius (n / d) : ℤ) : ℝ)

def chebyshev_abs_le_one : Prop :=
  ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → |8 * z ^ 2 - 8 * z + 1| ≤ 1

def three_moment_bound : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (w z : ι → ℝ), (∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) →
    |8 * (∑ i ∈ s, w i * (z i) ^ 2) - 8 * (∑ i ∈ s, w i * z i) + ∑ i ∈ s, w i| ≤
      ∑ i ∈ s, |w i|

def second_moment_cost : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (w z : ι → ℝ), (∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) →
    (∑ i ∈ s, w i) = 0 → (∑ i ∈ s, w i * z i) = 0 →
      8 * |∑ i ∈ s, w i * (z i) ^ 2| ≤ ∑ i ∈ s, |w i|

def sharp_three_nodes : Prop :=
  let z : Fin 3 → ℝ := ![0, 1/2, 1]
  let w : Fin 3 → ℝ := ![2, -4, 2]
  (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
    (∑ i, w i) = 0 ∧ (∑ i, w i * z i) = 0 ∧
    (∑ i, w i * (z i) ^ 2) = 1 ∧ (∑ i, |w i|) = 8

end LocalFiltersExpected
