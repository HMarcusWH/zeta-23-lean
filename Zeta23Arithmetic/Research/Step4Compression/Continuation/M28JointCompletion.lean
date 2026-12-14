import Zeta23Arithmetic.Research.Step4Compression.Continuation.M28SpectralJoin
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25AggregateComposition
import Zeta23Arithmetic.Research.Step4Compression.S34.JointBudget

/-! M28: two exact common-family joint receivers.  No attributed
reconstruction module is imported here.  The actual strong spectral and
paid common-completion supplies remain explicit premises. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm Data
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

/-- The same t, y, n, k, V, δ, Q, g from M25 satisfy both frozen joint
contracts when the strong M28 half-coverage is supplied.  No second
selection or new complement is introduced. -/
theorem m28_joint_receipts_of_half_paid (P : Parameters) (D : Data P)
    (hhalf : StrongHalfCoverage D) (hpaid : PaidStrongCompletion D) :
    JointQuotientReceipt D ∧ JointDefectReceipt D := by
  obtain ⟨hcov,hc2⟩ := m28_joint_coverage_of_half P D hhalf
  obtain ⟨ec,T,Pr,H,S,hd,hc,hb,hR,hQ,hS,hcover,hH⟩ := hhalf
  obtain ⟨t,n,k,y,V,δ,Q,g,hn,hk,hi,hr,hy,hq,hnear,hδ,hI,hV,hfull,hprice,h12,hB⟩ := hpaid
  let μ : ℝ := (finrank ℂ D.Column:ℝ)/(2*D.rowDim)
  let r : ℝ := 103*(D.rowDim:ℝ)/D.b^4
  let ε : ℝ := 1/D.b^4
  let L : ℝ := D.logB*D.budget
  have hd0 : 0<(D.rowDim:ℝ) := by exact_mod_cast hd
  have hc0 : 0<(finrank ℂ D.Column:ℝ) := by exact_mod_cast hc
  have hell : 64≤D.logB := D.le_of_hasLogBound
  have hL : 1≤L := by dsimp [L]; exact D.le_of_hasLogBound
  have hbgt : 0≤D.budget := (HasLogBound.pos D).le
  have hlog : D.logB=Real.log D.b := by simp [Data.b]
  obtain ⟨hql,hbig⟩ := m28_same_family_limits D.b D.logB
    (finrank ℂ D.Column) D.rowDim t.card n hb hc0 hd0 hc2 hell hlog hq hnear
  change (t.card:ℝ)≤Real.log (1/ε)/μ at hql
  have ht : t.card≤Nat.ceil (Real.log (1/ε)/μ) := by
    exact_mod_cast hql.trans (Nat.le_ceil _)
  change (D.rowDim:ℝ)-r-ε*D.rowDim≤n at hbig
  have hdim : (n:ℝ)+k=D.rowDim := by exact_mod_cast hk
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hqb : (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+Q+k*g-k*D.mainHeight≤
      n*(D.logB^2*D.budget) := by nlinarith only [hprice,hB]
  have hjoint := (quotient_joint_budget_rewrite n D.rowDim k D.mainHeight L δ Q g
    (D.logB^2*D.budget) hdim hn0).mp hqb
  have htol := m28_joint_tolerance_budget D.b D.logB (finrank ℂ D.Column)
    D.rowDim t.card L D.mainHeight D.budget hb hd0 hc2 hell hL hbgt rfl
    (m25_raw_main_height_abs P D) hq
  have htol' : (r+ε*D.rowDim)*max
      (D.logB^2*D.budget+D.b^3/4-D.mainHeight-D.logB*D.budget) 0+
      2*(t.card:ℝ)*finrank ℂ D.Column*D.budget+0≤
      D.rowDim*(D.logB^2*D.budget-3*(D.logB*D.budget)) := by
    have heq : D.logB*L=D.logB^2*D.budget := by dsimp [L]; ring
    rw [heq] at htol
    simpa only [r,ε,L,add_zero] using htol
  have hw : DefectHeightWitness D n k y V δ (D.b^3/4) 0 :=
    ⟨hn,hk,hi,hI,hV.le,m25_defect_of_paid_quotient P D n k y V δ Q g hfull hprice⟩
  constructor
  · exact ⟨μ,r,ε,hcov,t,n,k,y,V,δ,Q,g,ht,hn,hk,hi,hr,hy,hbig,hδ.le,hI,hV.le,hfull,
      by simpa only [L] using hjoint⟩
  · exact ⟨μ,r,ε,hcov,t,n,k,y,V,δ,D.b^3/4,0,ht,hw,hr,hy,hbig,hδ.le,htol'⟩

/-- The two exact original quantified supplier types, conditional on the
actual upstream source and arithmetic witnesses. No registry promotion. -/
theorem m28_joint_suppliers_of_half_paid
    (hhalf : ∀ (P : Parameters) (D : Data P), StrongHalfCoverage D)
    (hpaid : ∀ (P : Parameters) (D : Data P), PaidStrongCompletion D) :
    JointQuotientSupplier ∧ JointDefectSupplier := by
  constructor
  · intro P D
    exact (m28_joint_receipts_of_half_paid P D (hhalf P D) (hpaid P D)).1
  · intro P D
    exact (m28_joint_receipts_of_half_paid P D (hhalf P D) (hpaid P D)).2

end Zeta23Arithmetic.Research.Step4Compression.Continuation
