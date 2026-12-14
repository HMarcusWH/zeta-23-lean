import Mathlib

/-! Finite real deficit iteration, a helper for S3.04. It does not assert
that the actual projections have the required trace gain. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S3

theorem greedy_deficit_geometric (deficit : ℕ → ℝ) (D μ : ℝ)
    (hμ : μ ≤ 1) (h0 : deficit 0 ≤ D)
    (hstep : ∀ q : ℕ, deficit (q + 1) ≤ (1 - μ) * deficit q) :
    ∀ q : ℕ, deficit q ≤ D * (1 - μ)^q := by
  intro q
  induction q with
  | zero => simpa using h0
  | succ q ih =>
    calc
      deficit (q + 1) ≤ (1 - μ) * deficit q := hstep q
      _ ≤ (1 - μ) * (D * (1 - μ)^q) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hμ)
      _ = D * (1 - μ)^(q + 1) := by rw [pow_succ]; ring

theorem coverage_cost_rounding (c D q logSmall logBig : ℝ)
    (hD : 0 ≤ D) (hcost : q * c ≤ 4 * D * logSmall + 4 * D)
    (hlog : logSmall ≤ logBig) (hfour : 4 ≤ logBig) :
    q * c ≤ 5 * D * logBig := by
  have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * D by positivity)
  have h2 := mul_le_mul_of_nonneg_left hfour hD
  nlinarith only [hcost, h1, h2]

theorem coverage_rank_target (D H F r ε : ℝ)
    (hH : D - r ≤ H) (hF : H - F ≤ ε * D) : D - r - ε * D ≤ F := by linarith

end Zeta23Arithmetic.Research.Step4Compression.S3
