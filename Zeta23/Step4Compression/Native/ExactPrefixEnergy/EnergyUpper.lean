import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ZeroDetector
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.CoefficientBounds

/-!
# Elementary complete-energy endpoint bound

The exact prefix makes the remaining inverse-square mass equal to 1/(J+1).
Combining that identity with the actual uniform coefficient cap gives an
all-scale linear energy bound. This is the elementary upper estimate needed
for the Theta=1 branch; it does not assert the missing sublinear estimates.
-/

noncomputable section

open Finset Set MeasureTheory

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

theorem integrableOn_inverse_square_tail (A : ℝ) (hA : 0 < A) :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi A) := by
  simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat] using
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hA)

theorem integral_inverse_square_tail (A : ℝ) (hA : 0 < A) :
    (∫ x : ℝ in Ioi A, (x ^ 2)⁻¹) = A⁻¹ := by
  have h := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hA
  norm_num only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat] at h
  convert h using 1 <;> norm_num [Real.rpow_neg_one]

theorem energy_le_residualBound_sq_div_prefix (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    energy J o e ≤ residualBound J o e ^ 2 / ((J : ℝ) + 1) := by
  have hA : 0 < (J : ℝ) + 1 := by positivity
  have hA1 : (1 : ℝ) ≤ (J : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg J)
  have hi := (energy_integrable J o e hJ heven).mono_set (Ioi_subset_Ioi hA1)
  have hb := (integrableOn_inverse_square_tail ((J : ℝ) + 1) hA).const_mul
    (residualBound J o e ^ 2)
  calc
    _ = ∫ x : ℝ in Ioi ((J : ℝ) + 1), residual J o e x ^ 2 / x ^ 2 :=
      energy_eq_integral_tail J o e hJ heven
    _ ≤ ∫ x : ℝ in Ioi ((J : ℝ) + 1), residualBound J o e ^ 2 * (x ^ 2)⁻¹ := by
      apply setIntegral_mono_on hi hb measurableSet_Ioi
      intro x _
      have h := residual_square_bound J o e hJ heven x
      rw [abs_of_nonneg (sq_nonneg _)] at h
      simpa only [div_eq_mul_inv] using
        div_le_div_of_nonneg_right h (sq_nonneg x)
    _ = _ := by
      rw [integral_const_mul, integral_inverse_square_tail _ hA]
      rfl

theorem residualBound_le_coefficientCap (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    residualBound J o e ≤ 1 + (2 * (J : ℝ)) * coefficientCap o e := by
  unfold residualBound
  calc
    _ ≤ 1 + ∑ _d ∈ sourceSupport J, coefficientCap o e := by
      exact add_le_add (le_refl (1 : ℝ))
        (Finset.sum_le_sum (fun d _ => repairedWeight_abs_le_cap J o e hJ heven d))
    _ = _ := by simp [sourceSupport, Nat.cast_mul]

/-- A fixed parameter pair has a proved all-scale O(J) complete-energy majorant. -/
theorem energy_le_linear_coefficientCap (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    energy J o e ≤ (2 * coefficientCap o e + 1) ^ 2 * (J : ℝ) := by
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hA : 0 < (J : ℝ) + 1 := by positivity
  have hB : residualBound J o e ≤ (2 * coefficientCap o e + 1) * (J : ℝ) := by
    have h := residualBound_le_coefficientCap J o e hJ heven
    nlinarith
  have hsq := pow_le_pow_left₀ (residualBound_pos J o e).le hB 2
  have hratio : (J : ℝ) ^ 2 / ((J : ℝ) + 1) ≤ (J : ℝ) := by
    apply (div_le_iff₀ hA).mpr
    nlinarith
  calc
    _ ≤ residualBound J o e ^ 2 / ((J : ℝ) + 1) :=
      energy_le_residualBound_sq_div_prefix J o e hJ heven
    _ ≤ ((2 * coefficientCap o e + 1) * (J : ℝ)) ^ 2 / ((J : ℝ) + 1) :=
      div_le_div_of_nonneg_right hsq hA.le
    _ = (2 * coefficientCap o e + 1) ^ 2 *
        ((J : ℝ) ^ 2 / ((J : ℝ) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (sq_nonneg _)

end Zeta23.Step4Compression.Native.ExactPrefixEnergy
