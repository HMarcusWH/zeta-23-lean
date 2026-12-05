import Mathlib

/-! Scalar pieces of the Gamma proof. Actual signed integrals and both
asymptotic tail estimates remain to be joined; not GWIN.06. -/
namespace Zeta23.Step4Compression.Analytic.GWIN

theorem gamma_signed_mean_uniform_scalar (m m' X B : ℝ)
    (hX : 0 ≤ X) (hm : |m| ≤ B) (hm' : |m'| ≤ B) :
    |m - X * m'| ≤ (1 + X) * B := by
  calc
    |m - X * m'| ≤ |m| + |X * m'| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le m (-(X * m'))
    _ = |m| + X * |m'| := by rw [abs_mul, abs_of_nonneg hX]
    _ ≤ B + X * B := add_le_add hm (mul_le_mul_of_nonneg_left hm' hX)
    _ = _ := by ring

theorem gamma_window_tail_contradiction (E L U M : ℝ)
    (hE : 0 < E) (hL : L ≤ E / 8) (hU : U ≤ E / 8) (hm : |M| ≤ E / 4)
    (lower : E - L - U ≤ M) : False := by
  have hm' := (abs_le.mp hm).2
  linarith

end Zeta23.Step4Compression.Analytic.GWIN
