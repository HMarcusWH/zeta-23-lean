/-
The short-form span extraction is adapted from the original Data.exists_family_covolumeSq_le,
Alpöge / Claude / Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. The near-spanning threshold and translate budget are replaced by the
actual selected coverage receipt. Neither original enough_forms nor the original
short-family theorem is invoked.
-/
import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S3.GreedyGeometry
import Zeta23Arithmetic.Research.Step4Compression.S34.JointBudget

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators Fint
namespace Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S3

/-- Dimension transport for the actual source ranges. A coverage certificate
in coordinates must use these same ranges, not independently chosen matrices. -/
theorem source_span_rank_eq (D : Data P)
    (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (R : D.G → Submodule ℂ (Fin D.rowDim → ℂ))
    (hR : ∀ i, R i=(D.projectedPoincare i).range.map
      (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ))) (t : Finset D.G) :
    finrank ℂ (spanRanges R t)=finrank ℂ ↥(⨆ i ∈ t,(D.projectedPoincare i).range) := by
  have he : (⨆ i ∈ t,(D.projectedPoincare i).range :
      Submodule ℂ D.rows).map (e : D.rows →ₗ[ℂ] (Fin D.rowDim → ℂ)) =
        spanRanges R t := by
    simp only [spanRanges,Submodule.map_iSup,hR]
  rw [← he]
  exact e.finrank_map_eq _

theorem joint_coverage_short_family_receiver
    (P : Parameters) (D : Data P) (μ r ε : ℝ)
    (h : SourceCoverage D μ r ε) :
    JointShortReceipt D r ε (Nat.ceil (log (1/ε)/μ)) := by
  classical
  obtain ⟨e,R,Q,H,S,hR,hQ,hS,hμ,hμ1,hr,hε,hε1,hcov,hH⟩ := h
  obtain ⟨t,ht,hrank⟩ := greedy_orbit_coverage D.rowDim D.G R Q H S μ r ε
    hQ hS hμ hμ1 hr hε hε1 hcov hH
  rw [source_span_rank_eq D e R hR t] at hrank
  obtain ⟨q,q0,B,hB,⟨A,hA,hspanA,hsize⟩,hindex⟩ := D.short_forms
  let Y := Set.image2 (B ·) t A
  obtain ⟨y,hy,_,hi⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  have hspan : (⨆ i ∈ t,(D.projectedPoincare i).range :
      Submodule ℂ D.rows)=span ℂ Y := by
    simp [Y,← Set.iUnion_image_left,span_iUnion₂,hspanA]
    simp [hB,range_smul,q0.ne']
  refine ⟨t,ht,_,y,t.card*finrank ℂ D.Column*D.budget,hi,?_,?_,?_,
    le_rfl,hindex t _ y (Set.image2_subset_left hA <| hy ·),?_⟩
  · rw [hspan]
  · intro j
    rw [hspan]
    exact subset_span (hy j)
  · rwa [hspan] at hrank
  · intro σ
    exact covolumeSq_le (fun j => by
      obtain ⟨s,_,φ,hφ,hj⟩ := hy j
      simpa [hj] using hsize φ hφ s σ)

/-- Rank deficit and index costs are paid with their actual data-dependent
coefficients. In particular no inequality is multiplied by an unknown-sign
defect price. The existence of a completion with this price is not asserted. -/
theorem joint_scale_tolerance_receiver
    (P : Parameters) (D : Data P) (n k q : ℕ) (r ε δ K J : ℝ)
    (hn : 0<n) (hdim : n+k=D.rowDim)
    (hrank : (D.rowDim:ℝ)-r-ε*D.rowDim≤n)
    (hindex : δ≤q*finrank ℂ D.Column*D.budget)
    (hbudget : (r+ε*D.rowDim)*max
        (D.logB^2*D.budget+K-D.mainHeight-D.logB*D.budget) 0 +
        2*q*finrank ℂ D.Column*D.budget+J≤
        D.rowDim*(D.logB^2*D.budget-3*(D.logB*D.budget))) :
    (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+J+k*(K-D.mainHeight)≤
      n*(D.logB^2*D.budget) := by
  have hdim' : (n:ℝ)+k=D.rowDim := by exact_mod_cast hdim
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hk : (k:ℝ)≤r+ε*D.rowDim := by linarith
  apply joint_tolerance_overhead_budget n D.rowDim k (r+ε*D.rowDim)
    D.mainHeight (D.logB*D.budget) δ K J (D.logB^2*D.budget)
    hdim' hn' (by positivity) hk
  linarith only [hbudget,hindex]

/-- The source-matched spectral receiver proves the exact enough-forms
interface without using the original spread theorem. Coordinates are
transported by a linear equivalence; any physical metric matching used to
produce the certificate belongs to the supplier. -/
theorem exact_enough_of_source_spectral_coverage
    (P : Parameters) (D : Data P) (h : SourceSpectralCoverage D) :
    ExactEnough D := by
  classical
  obtain ⟨e,T,Q,H,S,hd,hc,hb,hR,hQ,hS,hcov,hH⟩ := h
  obtain ⟨t,ht,hrank⟩ := enough_forms_of_spectral_coverage
    D.rowDim (finrank ℂ D.Column) D.G T Q H S D.b hd hc hb hQ hS hcov hH
  rw [source_span_rank_eq D e (fun i=>LinearMap.range (T i).mulVecLin) hR t] at hrank
  exact ⟨hc,hd,t,ht,hrank⟩

end Zeta23Arithmetic.Research.Step4Compression.S34
