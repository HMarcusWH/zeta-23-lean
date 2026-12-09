import Zeta23.Step4Compression.Native.S5Prefix.QuotientBounds
import Zeta23.Step4Compression.Native.S5Prefix.MertensBound

/-! Finite cofactor costs for the actual signed-prefix energy.

These are support inequalities. The number of cofactor cells is retained
explicitly; a maximum-prefix bound is not silently treated as a quadratic
contraction supplier. No cofinal arithmetic estimate is assumed or proved.

Review status: source candidate, UNCOMPILED. The execution environment became
unavailable before the pinned compiler could be run. This file carries no
qualification or admission authority.
-/

noncomputable section
open Real
open scoped BigOperators
open Zeta23.Step4Compression.Native.S5

namespace Zeta23.Step4Compression.Native.S5Prefix

/-- The quadratic quantity is a sum, so passing from its maximum costs the
exact number of cofactor cells. This also covers an empty cofactor range. -/
theorem prefixQuad_le_card_mul_prefixMaxAll_sq (α X : ℝ) :
    prefixQuad α X ≤
      ((Finset.Icc 2 (cofactorCutoff α X)).card : ℝ) * (prefixMaxAll α X)^2 := by
  unfold prefixQuad
  calc
    (∑ k ∈ Finset.Icc 2 (cofactorCutoff α X), (normalizedPrefix α X k)^2) ≤
        ∑ _k ∈ Finset.Icc 2 (cofactorCutoff α X), (prefixMaxAll α X)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (normalized_prefix_nonneg α X k)
        (normalized_prefix_le_all α X k hk) 2
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- A same-horizon Mertens estimate bounds the quadratic sum only after
paying the exact cofactor cardinality. The cutoff parameter is unrestricted,
as in the existing maximum-prefix transfer theorem. -/
theorem prefixQuad_le_card_mul_mertens_bound_sq (α X B : ℝ)
    (hX : admissibleX X) (hB : 0 ≤ B)
    (hM : ∀ n : ℕ, (n : ℝ) ≤ X → |mertensSum n| ≤ B * sqrt n) :
    prefixQuad α X ≤
      ((Finset.Icc 2 (cofactorCutoff α X)).card : ℝ) * (2 * B * log X)^2 := by
  apply (prefixQuad_le_card_mul_prefixMaxAll_sq α X).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (prefix_max_all_nonneg α X)
    (prefixMaxAll_le_of_mertens_bound α X B hX hB hM) 2

/-- There is no cofactor contribution when the upper cutoff is zero or one. -/
theorem prefixQuad_eq_zero_of_cofactorCutoff_le_one (α X : ℝ)
    (hK : cofactorCutoff α X ≤ 1) : prefixQuad α X = 0 := by
  have hempty : Finset.Icc 2 (cofactorCutoff α X) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    have h := Finset.mem_Icc.mp hk
    omega
  simp only [prefixQuad, hempty, Finset.sum_empty]

end Zeta23.Step4Compression.Native.S5Prefix
