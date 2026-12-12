import Zeta23.Step4Compression.Native.S5Prefix.Obstruction.LowerRate

/-! Removing constants, choosing the exponent before the horizon, and paying
the right endpoint. No zero selection is inferred at zero displacement. -/
open Zeta23.Step4Compression.Native.S5
noncomputable section
namespace Zeta23.Step4Compression.Native.S5Prefix.Obstruction

/-- A projected form of (A). The real power window may be wider than M * X^d.
A single beta and constant must work for every sufficiently large X at fixed d. -/
def PowerArc (j : ℕ) (a : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d < standardAlpha j →
    ∃ β c H : ℝ, 1 / 2 + a - d ≤ β ∧ 0 < c ∧
      ∀ X : ℝ, H ≤ X → admissibleX X →
        ∃ n : ℕ, cutoff (standardAlpha j) X < n ∧
          (n : ℝ) ≤ X ^ (1 - standardAlpha j + d) ∧
          c * (X ^ (1 - standardAlpha j + d)) ^ β ≤
            |mertensSum n - mertensSum (cutoff (standardAlpha j) X)|

theorem pay_constant (c d X : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hX : Real.exp (Real.log c / d) ≤ X) : c ≤ X ^ d := by
  have hx := (Real.exp_pos _).trans_le hX
  apply (Real.le_rpow_iff_log_le hc hx).mpr
  have ht := Real.log_le_log (Real.exp_pos _) hX
  rw [Real.log_exp] at ht
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp ht

theorem witness_of_powerArc (j : ℕ) (a : ℝ) (hj : 1 ≤ j) (ha : 0 ≤ a)
    (hp : PowerArc j a) : SignedWitness j a := by
  intro η hη
  let α := standardAlpha j
  have hα : 0 < α ∧ α < 1 := alpha_range j hj
  let d := min (α / 2) (η / 4)
  have hd : 0 < d := lt_min (half_pos hα.1) (by positivity)
  have hdα : d < α := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hα.1])
  have hdη : d ≤ η / 4 := min_le_right _ _
  obtain ⟨β, c, H, hβ, hc, h⟩ := hp d hd hdα
  let t := 1 - α + d
  have ht : 0 < t := by dsimp [t]; linarith only [hd, hα.2]
  have ht' : t < 1 := by dsimp [t]; linarith only [hdα]
  let b := (1 - α) * (a - 1 / 2) - η
  have hgap : b + η / 2 ≤ t * (β - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hβ ht.le
    have h2 := mul_le_mul_of_nonneg_right ht'.le hd.le
    dsimp [t] at h1 h2
    dsimp [t, b]
    linarith only [h1, h2, mul_nonneg hd.le ha, hdη, hd]
  let H₁ := Real.exp (Real.log 2 / (1 - t))
  let H₂ := Real.exp (Real.log (1 / c) / (η / 2))
  refine ⟨max H (max H₁ H₂), ?_⟩
  intro X hX hA
  have hx : 0 < X := (Real.exp_pos 4).trans_le hA.1
  have hx1 : 1 ≤ X := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)).trans hA.1
  have hx' := (le_max_right H (max H₁ H₂)).trans hX
  have hbig := pay_constant 2 (1 - t) X (by norm_num) (sub_pos.mpr ht')
    ((le_max_left H₁ H₂).trans hx')
  have hcost := pay_constant (1 / c) (η / 2) X (by positivity) (half_pos hη)
    ((le_max_right H₁ H₂).trans hx')
  obtain ⟨n, hn, hnu, hlarge⟩ := h X ((le_max_left _ _).trans hX) hA
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hy := Real.rpow_pos_of_pos hx t
  have hyx : X ^ t ≤ X / 2 := by
    rw [Real.rpow_sub hx, Real.rpow_one] at hbig
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simpa [mul_comm] using (le_div_iff₀ hy).mp hbig
  refine ⟨n, hn, hnu.trans hyx, (le_div_iff₀ hn').mpr ?_⟩
  have hunit : 1 ≤ c * X ^ (η / 2) := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hcost
  have hb : X ^ b ≤ c * X ^ (t * (β - 1)) := by
    calc
      X ^ b ≤ X ^ b * (c * X ^ (η / 2)) := le_mul_of_one_le_right
        (Real.rpow_pos_of_pos hx b).le hunit
      _ = c * X ^ (b + η / 2) := by rw [Real.rpow_add hx]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hgap) hc.le
  calc
    X ^ b * (n : ℝ) ≤ X ^ b * X ^ t :=
      mul_le_mul_of_nonneg_left hnu (Real.rpow_pos_of_pos hx b).le
    _ ≤ c * X ^ (t * (β - 1)) * X ^ t := mul_le_mul_of_nonneg_right hb hy.le
    _ = c * (X ^ t) ^ β := by
      rw [Real.rpow_mul hx.le, Real.rpow_sub_one hy.ne', mul_assoc, div_mul_cancel₀ _ hy.ne']
    _ ≤ _ := hlarge

theorem not_cofinal_of_powerArc (j : ℕ) (θ a : ℝ) (hj : 1 ≤ j) (hθ : θ < 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (h : PowerArc j a) : ¬ CofinalAt j θ a :=
  not_cofinal j θ a hj hθ ha ha' (lower_of_signedWitness j a hj
    (witness_of_powerArc j a hj ha h))

end Zeta23.Step4Compression.Native.S5Prefix.Obstruction
end
