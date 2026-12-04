import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightReceipts
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49Budget
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightScale

/-! Keep the actual M48 tagged prefix through the entire completion.
The attributed supply is a separate module. Candidate source only. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters}

/-- Fixed p; no existential reselection of t, q, y, V or δ. -/
theorem m49_completion_of_prefix (D : Data P) (p : M48StrongPrefix D)
    (hgen : PeriodGeneratorSpan D) :
    Nonempty (M49FixedCompletion D p.w.basis.n p.w.basis.y (m49PrefixV D p) (m49PrefixDelta D p)) :=
  m49_fixed_completion_exists D p.w.basis.n p.w.basis.y (m49PrefixV D p) (m49PrefixDelta D p)
    hgen p.w.basis.row_independent p.w.index p.w.covolume

theorem m49_tagged_receipt (D : Data P) (hshort : Nonempty (M48StrongPrefix D))
    (hgen : PeriodGeneratorSpan D) : Nonempty (M49TaggedReceipt D) := by
  obtain ⟨p⟩ := hshort
  obtain ⟨w⟩ := m49_completion_of_prefix D p hgen
  exact ⟨⟨p,w⟩⟩

/-- Keep the existing quarter-price budget interface, but sharpen its
numerical bound using b≤L. -/
theorem m49_tagged_budget (D : Data P) (r : M49TaggedReceipt D) :
    (2*(D.rowDim:ℝ)+r.prefix.w.basis.n)*(D.logB*D.budget)+
      2*m49PrefixDelta D r.prefix+(r.completion.k:ℝ)*(D.b^3/4-D.mainHeight) ≤
      (23/2:ℝ)*(r.prefix.w.basis.n:ℝ)*(D.logB*D.budget) := by
  let p := r.prefix
  let w := r.completion
  have hb : 1000≤D.b := D.le_of_hasLogBound
  have hb0 : 0<D.b := by linarith
  have hd : 0<(D.rowDim:ℝ) := by exact_mod_cast p.d_pos
  have hdim : (p.w.basis.n:ℝ)+(w.k:ℝ)=D.rowDim := by exact_mod_cast w.dim_eq.symm
  have hk' : (w.k:ℝ)≤104/D.b^4*(D.rowDim:ℝ) := by
    nlinarith only [p.strong_rank,hdim]
  have hk : (w.k:ℝ)*D.b^4≤104*D.rowDim := by
    have h := mul_le_mul_of_nonneg_right hk' (show 0≤D.b^4 by positivity)
    have he : (104/D.b^4*(D.rowDim:ℝ))*D.b^4=104*D.rowDim := by
      field_simp [hb0.ne'] <;> ring
    rwa [he] at h
  have hq : (p.w.basis.used.card:ℝ)*finrank ℂ D.Column≤
      (80/19:ℝ)*D.rowDim*D.logB+finrank ℂ D.Column := by
    simpa [Data.b] using p.strong_cost
  have hell : 64≤D.logB := D.le_of_hasLogBound
  have hL : D.b≤D.logB*D.budget := D.le_of_hasLogBound
  have hB : 0≤D.budget := (Data.HasLogBound.pos D).le
  exact m49_budget_eleven_half D.b D.logB (finrank ℂ D.Column) D.rowDim
    p.w.basis.n w.k p.w.basis.used.card (D.logB*D.budget) D.mainHeight
    (m49PrefixDelta D p) D.budget hb hd p.col_le hell hB hL rfl hdim
    (by positivity) hk hq le_rfl (m49_raw_main_height_abs P D)

/-- Sharper remainder, with the direct Fischer height path. -/
theorem m49_remainder_eleven_half (D : Data P) (r : M49TaggedReceipt D) :
    D.m*D.remainder≤(23/2:ℝ)*(D.logB*D.budget) := by
  have hdim : (r.prefix.w.basis.n:ℝ)+(r.completion.k:ℝ)=D.rowDim := by
    exact_mod_cast r.completion.dim_eq.symm
  have hn : 0<(r.prefix.w.basis.n:ℝ) := by exact_mod_cast r.prefix.n_pos
  have hp := m49_price_quarter r.completion
  have hb := m49_tagged_budget D r
  exact m49_scalar_cancel D.rowDim r.prefix.w.basis.n r.completion.k D.mainHeight
    (D.logB*D.budget) (D.m*D.remainder) (m49PrefixV D r.prefix) (m49PrefixDelta D r.prefix)
    (m49Q D r.completion.k+(r.completion.k:ℝ)*m49G D) hdim hn rfl
    (by linarith only [m49_paired_lower r.completion]) (by nlinarith only [hp,hb])

end Zeta23Arithmetic.Research.Step4Compression.Continuation
