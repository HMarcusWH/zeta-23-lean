import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Generic spectral count bound from the M42 archive
(SHA-256 53f664fe4f256c88bda8fbd47e5f4bcbe644ef7f706fed7c2271ecfe3bcad9f4).
This scalar reduction does not consume any actual frame trace. -/
noncomputable section
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Slightly sharper rational Young bound than M28's t/4 + 19ed.
No division by e or t, and the zero-defect case is included. -/
theorem m42_low_count80 (c d e t : ℝ) (hc : 0<c) (hd : 0<d)
    (he : 0≤e) (ht : 0≤t)
    (h : (c/d)*(t-Real.sqrt (19*e*d*t)-(1001/1000:ℝ)*e*d)≤(c/d)*(t/2)) :
    t≤80*e*d := by
  have ha := div_pos hc hd
  have hh := le_of_mul_le_mul_left h ha
  have hroot : Real.sqrt (19*e*d*t)≤(6/25:ℝ)*t+(475/24:ℝ)*e*d := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [sq_nonneg ((6/25:ℝ)*t-(475/24:ℝ)*e*d)]
  nlinarith only [hh,hroot,mul_nonneg he hd.le]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
