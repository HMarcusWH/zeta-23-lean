import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PhysicalBlocks
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35IsotypicReceiverCore
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets

/-! Exact conditional M35 aggregation with an explicit genuine block witness. -/
noncomputable section
open Module Matrix Finset Fintype Submodule LinearMap
open scoped InnerProductSpace Matrix BigOperators
open scoped Fint
open Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

set_option synthInstance.maxHeartbeats 200000 in
/-- Exact frozen isotypic certificate from genuine physical eigencopies
and the new actual lifted energy. The weighted tail and partial traces
are conclusions, not premises of this receiver. -/
lemma m35_isotypic_of_physical_blocks (h : D.M35LiftedEnergyReceipt)
    (B : D.M35PhysicalBlocks) : SourceIsotypicCertificate D := by
  classical
  letI : FiniteDimensional ℂ D.m35LiftedRows := D.m35LiftEquiv.finiteDimensional
  obtain ⟨hd,hc,hb,H,hH,henergy⟩ := h
  let a : ℝ := (finrank ℂ D.Column:ℝ)/D.rowDim
  let mu : ℝ := a/4
  let hi : ℝ := (99/200:ℝ)*a
  let f (z : D.m35LiftedRows) : ℝ :=
    (∑ s : D.G,‖(((D.projectedPoincare s).range).map D.m35LiftMap).starProjection (𝕜 := ℂ) z‖^2)/
      (Fintype.card D.G:ℝ)
  have ha : 0<a := by dsimp [a]; positivity
  have hgap : mu<hi := by dsimp [mu,hi]; linarith
  have hhigh (z : D.m35LiftedRows) (hz : z∈H) : hi*‖z‖^2≤f z := by
    have hh := henergy z
    rw [Submodule.starProjection_eq_self_iff.mpr hz] at hh
    simpa only [f, hi, a] using hh
  have hlift : finrank ℂ D.m35LiftedRows = D.rowDim :=
    D.m35LiftEquiv.finrank_eq.symm
  have hcount := m35_diagonal_tail D.rowDim B.coord hlift
    (fun j=>B.theta (B.idx.symm j).1 (B.idx.symm j).2.2) f H mu hi hgap B.norm_eq
    (by intro z; simpa only [f] using B.energy_diagonal z) hhigh
  have hcount' : ((Finset.univ.filter (fun j=>B.theta (B.idx.symm j).1 (B.idx.symm j).2.2 < mu)).card:ℝ)+
      (finrank ℂ H:ℝ)≤D.rowDim := by exact_mod_cast hcount
  have hquart : ((Finset.univ.filter (fun j=>B.theta (B.idx.symm j).1 (B.idx.symm j).2.2 < mu)).card:ℝ)≤
      81*(D.rowDim:ℝ)/D.b^4 := by
    have he : (1-81/D.b^4)*(D.rowDim:ℝ)=(D.rowDim:ℝ)-81*(D.rowDim:ℝ)/D.b^4 := by ring
    rw [he] at hH
    linarith only [hH,hcount']
  have hweighted := m35_repeated_count B.r D.rowDim B.d B.m B.idx B.theta mu
  rw [hweighted] at hquart
  let ls (b : Fin B.r) (i : Fin (B.m b)) : ℝ := (B.d b:ℝ)*B.theta b i
  have htail : (∑ b,(B.d b:ℝ)*(Finset.univ.filter (fun i : Fin (B.m b)=>
      ls b i < (B.d b:ℝ)*finrank ℂ D.Column/(4*D.rowDim))).card)≤2*(D.rowDim:ℝ)/D.b^2 := by
    have hmu : mu=(finrank ℂ D.Column:ℝ)/(4*D.rowDim) := by dsimp [mu,a]; ring
    have he (b : Fin B.r) : (Finset.univ.filter (fun i : Fin (B.m b)=>
      ls b i < (B.d b:ℝ)*finrank ℂ D.Column/(4*D.rowDim))) =
        Finset.univ.filter (fun i : Fin (B.m b)=> B.theta b i < mu) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [hmu]
      exact m35_threshold_equiv _ _ _ _ (by positivity) (by exact_mod_cast B.dim_pos b)
    simp_rw [he]
    exact hquart.trans (m35_quartic_to_quadratic D.b D.rowDim hb (by positivity))
  refine ⟨D.m35LiftEquiv.trans B.coord,B.Q,B.U,B.r,B.d,B.m,B.idx,ls,hd,hc,hb,
    B.dim_pos,?_,B.actual_projection,B.one,B.mul,B.unitary,B.covariance,?_,?_,htail⟩
  · intro x y
    exact B.inner_eq (D.m35LiftMap x) (D.m35LiftMap y)
  · intro b i
    have htrace := m35_copy_trace B.idx B.Q B.U B.theta B.covariance (by
      intro a b
      by_cases hab : a = b
      · subst b
        simpa only [if_pos rfl] using B.diagonal a a
      · simpa only [if_neg hab] using B.diagonal a b) b i (B.copy_invariant b i)
    simpa only [ls, Complex.ofReal_mul, Complex.ofReal_natCast] using htrace.symm
  · intro x y
    rw [B.diagonal]
    by_cases hxy : x=y
    · subst y
      simp only [if_pos rfl]
      have hn : (B.d x.1:ℝ)≠0 := by exact_mod_cast (B.dim_pos x.1).ne'
      dsimp [ls]
      field_simp [hn]
    · simp [hxy]
end Data
