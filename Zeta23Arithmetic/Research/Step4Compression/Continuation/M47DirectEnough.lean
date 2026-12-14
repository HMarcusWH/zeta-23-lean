import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47ActualRowRank
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47TraceRank
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42ActualTrace
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets

/-! M47: direct actual S3 suppliers, on the same D and its exact ramified
ranges. No new proof of the retained source estimates, no old spread or
old enough-forms theorem value. All candidate bodies remain uncompiled. -/
noncomputable section
open Module Finset Submodule LinearMap Real Parameters
open scoped InnerProductSpace BigOperators Fint
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S3
namespace Data
variable {P} (D : Data P)

/-- Convert the literal trace estimate into a distinct-index gain on an
abstract row subspace. Specialize to the arithmetic ranges only after
the rank arithmetic and the finite-supremum identities are checked. -/
private theorem m47_row_distinct_gain {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Fintype I] [Nonempty I] [DecidableEq I]
    (W : Submodule ℂ V) (R : I → Submodule ℂ W) (c : ℕ) (b : ℝ)
    (trace : 0 < finrank ℂ W ∧ 0 < c ∧ 1000 ≤ b ∧
      ∀ (n : ℕ) (z : Fin n → W), Orthonormal ℂ z →
        ((c : ℝ) / finrank ℂ W) * ((n : ℝ) -
          Real.sqrt (19 * (b^4)⁻¹ * finrank ℂ W * n) -
          (1001/1000 : ℝ) * (b^4)⁻¹ * finrank ℂ W) ≤
        (∑ s : I, ∑ j, ‖(R s).starProjection (z j)‖^2) / (Fintype.card I : ℝ)) :
    ∀ t : Finset I,
      (finrank ℂ ↥(⨆ s ∈ t, R s) : ℝ) < (1 - 102 / b^4) * finrank ℂ W →
      ∃ i ∉ t, (19/20 : ℝ) * ((c : ℝ) / finrank ℂ W) *
        ((1 - 102 / b^4) * finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, R s)) ≤
        (finrank ℂ ↥(⨆ s ∈ insert i t, R s) : ℝ) - finrank ℂ ↥(⨆ s ∈ t, R s) := by
  obtain ⟨hd, hc, _, htrace⟩ := trace
  have hd0 : 0 < (finrank ℂ W : ℝ) := by exact_mod_cast hd
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast hc
  intro t ht
  let F : Submodule ℂ W := ⨆ s ∈ t, R s
  let e : ℝ := (b^4)⁻¹
  let τ : ℝ := (finrank ℂ W : ℝ) - finrank ℂ F
  have hτ : 0 ≤ τ := sub_nonneg.mpr (by exact_mod_cast Submodule.finrank_le F)
  obtain ⟨s, hs⟩ := m47_gain_from_trace R c e htrace F
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hg := m47_paid_gain102 c (finrank ℂ W) τ e _ hc0 hd0 hτ he hs
  have hident : τ - 102 * e * finrank ℂ W =
      (1 - 102 / b^4) * finrank ℂ W - finrank ℂ F := by
    dsimp only [τ, e]
    rw [div_eq_mul_inv]
    ring
  rw [hident] at hg
  have hpos : 0 < (19/20 : ℝ) * ((c : ℝ) / finrank ℂ W) *
      ((1 - 102 / b^4) * finrank ℂ W - finrank ℂ F) :=
    mul_pos (mul_pos (by norm_num) (div_pos hc0 hd0)) (sub_pos.mpr ht)
  refine ⟨s, ?_, ?_⟩
  · intro hm
    have hsub : R s ≤ F := le_iSup_of_le s (le_iSup_of_le hm le_rfl)
    rw [sup_eq_left.mpr hsub, sub_self] at hg
    exact (not_le_of_gt hpos) hg
  · have hspan : (⨆ j ∈ insert s t, R j) = F ⊔ R s :=
      (Finset.iSup_insert s t R).trans (sup_comm _ _)
    have hrank := congrArg (fun K : Submodule ℂ W => finrank ℂ ↥K) hspan
    rw [hrank]
    exact hg

/-- Actual gain with the improved 102 threshold. Retains the exact finite
set of translates, and the same span before and after each insertion. -/
lemma m47_actual_distinct_gain_candidate :
    ∀ t : Finset D.G,
      (finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range):ℝ)<(1-102/D.b^4)*D.rowDim →
      ∃ i∉t, (19/20:ℝ)*((finrank ℂ D.Column:ℝ)/D.rowDim)*
        ((1-102/D.b^4)*D.rowDim-finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range))≤
        (finrank ℂ ↥(⨆ s ∈ insert i t,(D.projectedPoincare s).range):ℝ)-
          finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) := by
  exact m47_row_distinct_gain D.rows (fun s : D.G => (D.projectedPoincare s).range)
    (finrank ℂ D.Column) D.b D.m42_actual_trace_candidate

/-- Preserve the existing M23 103/104 budget interface exactly. -/
lemma m47_actual_distinct_gain103_candidate :
    ∀ t : Finset D.G,
      (finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range):ℝ)<(1-103/D.b^4)*D.rowDim →
      ∃ i∉t, (19/20:ℝ)*((finrank ℂ D.Column:ℝ)/D.rowDim)*
        ((1-103/D.b^4)*D.rowDim-finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range))≤
        (finrank ℂ ↥(⨆ s ∈ insert i t,(D.projectedPoincare s).range):ℝ)-
          finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) := by
  intro t ht
  have h : (1-103/D.b^4)*(D.rowDim:ℝ)≤(1-102/D.b^4)*D.rowDim := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (by positivity)) 1
  obtain ⟨s,hs,hg⟩ := D.m47_actual_distinct_gain_candidate t (ht.trans_le h)
  exact ⟨s,hs,(mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (by positivity)).trans hg⟩

lemma m47_row_ratio_six_candidate :
    (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim := by
  have h : (1-6/D.b^4:ℝ)≤1-5*(D.b^4)⁻¹ := by
    rw [div_eq_mul_inv]
    nlinarith only [show 0≤(D.b^4)⁻¹ by positivity]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans D.m47_actual_row_rank_candidate

/-- Direct trace selection feeds the unchanged original strong budget,
not the older near-spanning budget alone. -/
lemma m47_strong_selection_candidate :
    ∃ t : Finset D.G,
      (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*Real.log D.b+finrank ℂ D.Column ∧
      (1-104/D.b^4)*D.rowDim≤finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) := by
  classical
  have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  have hd := D.m47_actual_positive_row_candidate
  exact m23_direct_selection D.G (fun t => finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range))
    D.b (finrank ℂ D.Column) D.rowDim D.le_of_hasLogBound (by exact_mod_cast hc)
    (by exact_mod_cast hd) D.m47_row_ratio_six_candidate D.m47_actual_distinct_gain103_candidate

lemma m47_exact_enough_candidate : ExactEnough D := by
  have hc : 0<finrank ℂ D.Column := finrank_pos_iff.2 D.columnCoords.nontrivial
  exact m23_exact_enough_of_paid_gain P D hc D.m47_actual_positive_row_candidate
    D.le_of_hasLogBound D.m47_row_ratio_six_candidate D.m47_actual_distinct_gain103_candidate
end Data

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
/-- Exact frozen S3.11::direct-enough candidate, no spectral/metric premise. -/
theorem m47_direct_enough_supplier_candidate : enough_forms_via_projected_coverage_direct_target := by
  intro P D
  exact D.m47_exact_enough_candidate
end Zeta23Arithmetic.Research.Step4Compression.Continuation
