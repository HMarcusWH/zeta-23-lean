import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42SpectralHalf
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PeterssonReceipt

/-! Exact M35 receipt bridge. Not an independent proof of the retained
arithmetic, nor a replacement of any frozen proposition. Uncompiled. -/

noncomputable section
open Module Fintype Fint Submodule
open scoped InnerProductSpace BigOperators
namespace Data
variable {P} (D : Data P)

/-- The original stronger-metric M35 statement is kept literally. -/
lemma m42_actual_petersson_half_candidate : D.M35PeterssonHalfReceipt := by
  obtain ⟨hd,hc,hb,H,hH,hE⟩ := D.m42_actual_half80_candidate
  refine ⟨hd,hc,hb,H,?_,hE⟩
  apply le_trans _ hH
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hpos : 0<D.b := by linarith
  have h : (80:ℝ)/D.b^4≤81/D.b^4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith only [h]
end Data
