import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Number of right-endpoint samples in the actual R3 clipped uniform grid.
This support bound counts indices. Repeated clipped samples can only reduce
its distinct cardinality. It makes no arithmetic population assertion. -/
noncomputable section
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

/-- The grid needs fewer than `Y^(1-s)+2` sample indices. -/
theorem clipped_grid_index_count_lt (s Y : ℝ) (hY : 1 ≤ Y) :
    (Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) : ℝ) + 1 <
      Y ^ (1 - s) + 2 := by
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hstep : 0 < Y ^ (1 / 2 + s) := Real.rpow_pos_of_pos hYpos _
  have hwide : Y ≤ Y ^ (3 / 2 : ℝ) := by
    calc
      Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hceil := Nat.ceil_lt_add_one
    (div_nonneg (sub_nonneg.mpr hwide) hstep.le)
  have hratio : (Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s) ≤ Y ^ (1 - s) := by
    calc
      _ ≤ Y ^ (3 / 2 : ℝ) / Y ^ (1 / 2 + s) :=
        div_le_div_of_nonneg_right (sub_le_self _ hYpos.le) hstep.le
      _ = Y ^ (1 - s) := by
        rw [← Real.rpow_sub hYpos]
        congr 1 <;> ring
  linarith

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
