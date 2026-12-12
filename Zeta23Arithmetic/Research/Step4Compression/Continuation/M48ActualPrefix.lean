import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47DirectEnough
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ShortWitness
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48StrongPrefix

/-! The archived M48 strong-prefix construction, isolated at the
actual M47 trace selection and the tagged short-witness interface. -/
noncomputable section
open Finset Module Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

variable {P : Parameters}

/-- For any supplied normalization, select once using the actual M47
strong trace route, then retain all the basis provenance. -/
theorem m48_strong_prefix_of_normalization (D : Data P)
    (hN : Nonempty (M48Normalization D)) : Nonempty (M48StrongPrefix D) := by
  obtain ⟨N⟩ := hN
  obtain ⟨t,ht,hr⟩ := D.m47_strong_selection_candidate
  obtain ⟨w⟩ := m48_short_witness D N t
  have hc : 0 < finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  have hd := D.m47_actual_positive_row_candidate
  have hb : 1000 ≤ D.b := D.le_of_hasLogBound
  have hb0 : 0 < D.b := by linarith
  have hb4 : (208:ℝ) ≤ D.b^4 := by
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at hh
    linarith
  have h5 : 5*(D.b^4)⁻¹ ≤ (1/2:ℝ) := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdim := D.m47_actual_row_rank_candidate
  have hc2 : (finrank ℂ D.Column:ℝ) ≤ 2*D.rowDim := by
    have h := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-5*(D.b^4)⁻¹ by linarith)
      (show 0≤(finrank ℂ D.Column:ℝ) by positivity)
    linarith only [h,hdim]
  have hd0 : 0 < (D.rowDim:ℝ) := by exact_mod_cast hd
  have ht' : (w.basis.used.card:ℝ) ≤ t.card := by exact_mod_cast w.basis.used_card_le_original
  have hstrong := (mul_le_mul_of_nonneg_right ht'
    (show 0≤(finrank ℂ D.Column:ℝ) by positivity)).trans ht
  rw [← w.original_dim] at hr
  have hfrac : (104:ℝ)/D.b^4 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hn : 0 < w.basis.n := by
    have hp : 0 < (1-104/D.b^4)*(D.rowDim:ℝ) := mul_pos (by linarith) hd0
    exact_mod_cast hp.trans_le hr
  exact ⟨{
    t := t
    w := w
    c_pos := hc
    d_pos := hd
    col_le := hc2
    n_pos := hn
    strong_cost := hstrong
    strong_rank := hr
    old_cost := m48_old_cost_of_strong _ _ _ _ hb hd0.le hc2 hstrong
    old_rank := m48_old_rank_of_strong _ _ _ hb hd0.le hr }⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
