import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedClearanceScalar
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedDiagonalPrice

/-! R2-03: a uniform obstruction on every actual admissible selected family
at the retained served-prime example. The underlying collision estimate
and actual local clearing construction retain their existing
Alpöge / Claude / Anthropic attribution and upstream source.

Only the price of this uniform diagonal construction is bounded below.
No assertion is made about optimal local matrices, the minimum IndexLe
price, or impossibility of the strict selected-index supplier. -/

noncomputable section
open Real Parameters
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus

/-- Every admissible selected prefix retains at least half the actual row
dimension. The statement includes row dimension zero. -/
theorem selected_near_half {P : Parameters} (D : Data P) (w : M48SelectedPrefix D) :
    (D.rowDim : ℝ) / 2 ≤ w.n := by
  have hb : (4 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb2 : (8 : ℝ) ≤ D.b ^ 2 := by nlinarith
  have hbpos : 0 < D.b ^ 2 := by positivity
  have hfrac : 4 / D.b ^ 2 ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hbpos).mpr
    nlinarith
  have hcoef : (1 : ℝ) / 2 ≤ 1 - 4 / D.b ^ 2 := by linarith
  calc
    _ = ((1 : ℝ) / 2) * D.rowDim := by ring
    _ ≤ (1 - 4 / D.b ^ 2) * D.rowDim :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ ≤ _ := w.near

/-- Even after admissible re-selection, this actual diagonal certificate's
one-prime logarithmic cost exceeds the entire selected cap by `logB^39`.
Positive row dimension is a hypothesis only of this obstruction. -/
theorem selected_served_diagonal_gap (D : Data m48ServedParameters) (w : M48SelectedPrefix D)
    (hr : 0 < D.rowDim) :
    (5 * (D.rowDim : ℝ) * log (1 + D.b^2) * D.budget) * D.logB^39 <
      (w.n : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * log (535919 : ℝ) := by
  have hb : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hcub : 1 + D.b^2 ≤ D.b^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg D.b), sq_nonneg (D.b - 1)]
  have hlog : log (1 + D.b^2) ≤ 3 * D.logB := by
    calc
      _ ≤ log (D.b^3) := log_le_log (by positivity) hcub
      _ = _ := by simp [log_pow, Data.b]
  have hlp : 1 ≤ log (535919 : ℝ) := (le_log_iff_exp_le (by norm_num)).mpr
    (exp_one_lt_three.le.trans (by norm_num))
  exact selected_clearance_scalar_gap D.logB D.rowDim w.n D.budget
    (D.m48ProjectedClearance 535919) (log (1 + D.b^2)) (log (535919 : ℝ))
    D.le_of_hasLogBound (Nat.cast_pos.mpr hr) (selected_near_half D w)
    (Data.HasLogBound.pos D) (m48_served_clearance_lower D) hlog hlp

/-- The specific full-row diagonal construction cannot certify the frozen
selected cap for any positive-dimensional admissible prefix. Alternative
non-diagonal or nonuniform-depth certificates are not excluded. -/
theorem selected_served_diagonal_cannot_meet_cap
    (D : Data m48ServedParameters) (w : M48SelectedPrefix D) (hr : 0 < D.rowDim) :
    ¬ ((w.n : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * log (535919 : ℝ) ≤
      5 * (D.rowDim : ℝ) * log (1 + D.b^2) * D.budget) := by
  have hL : (1 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hpow : 1 ≤ D.logB ^ 39 := one_le_pow₀ hL
  have hcap : 0 ≤ 5 * (D.rowDim : ℝ) * log (1 + D.b^2) * D.budget := by
    have hlog : 0 ≤ log (1 + D.b^2) := log_nonneg (by nlinarith [sq_nonneg D.b])
    have hB : 0 < D.budget := Data.HasLogBound.pos D
    positivity
  exact not_le_of_gt ((le_mul_of_one_le_right hcap hpow).trans_lt
    (selected_served_diagonal_gap D w hr))

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
