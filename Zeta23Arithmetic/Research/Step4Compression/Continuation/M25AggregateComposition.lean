/-
M25 candidate. The raw main-height estimate adapts the explicitly
attributed scale argument in New/Endgame/ShortAndEnough.lean, Alpöge /
Claude / Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. It estimates H alone and does not invoke the old combined
height/remainder theorem. No independent proof of its arithmetic inputs.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CompletionDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CommonCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M23RankBudget

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm Data
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- Only the main-height scale is needed. The prime sum estimate is the
retained arithmetic argument, stated before the old combined coarse
height/remainder theorem. Candidate scale elaboration remains pending. -/
theorem m25_raw_main_height_abs (P : Parameters) (D : Data P) :
    |D.mainHeight| ≤ D.b^3 := by
  have {σ y l} [h : D.HasLogUpper (D.a * (2 * y)) l] :
      D.HasLogUpper (D.primeSum y σ) l :=
    ⟨h.1.trans' (by grw [primeSum, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ |2 * y|]
      <;> simp [posPart, abs_of_nonneg]; grw [(lambdaClass_nonneg_and_abs_le ..).2,
      ← nominalWeight_nonneg, le_abs_self y]; simp_all [field])⟩
  unfold Data.mainHeight Data.dirCost Data.jetSize
  exact D.le_of_hasLogBound

/-- Literal selected-family and period-generator premises feed the same
common quotient witness. The M23 scalar receiver is invoked only after
all of its actual prices and dimension inequalities have been assembled. -/
theorem m25_strong_completion_of_short
    (P : Parameters) (D : Data P)
    (hd : 0<D.rowDim) (hc : (finrank ℂ D.Column:ℝ)≤2*D.rowDim)
    (hshort : StrongShortFamily D) (hgen : PeriodGeneratorSpan D) :
    PaidStrongCompletion D := by
  classical
  obtain ⟨t,n,y,hi,hn,hy,ht,hnear,hI,hV⟩ := hshort
  let V : ℝ := (n:ℝ)*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)
  let δ : ℝ := (t.card:ℝ)*finrank ℂ D.Column*D.budget
  let L : ℝ := D.logB*D.budget
  obtain ⟨k,Q,g,hdim,hfull,hprice⟩ :=
    m25_common_quotient_of_period_generators P D n y V δ hgen hi hI hV
  have hb : 1000≤D.b := D.le_of_hasLogBound
  have hb0 : 0<D.b := by linarith
  have hd0 : 0<(D.rowDim:ℝ) := by exact_mod_cast hd
  have hdim' : (n:ℝ)+k=D.rowDim := by exact_mod_cast hdim.symm
  have hnear' : (k:ℝ)≤104/D.b^4*(D.rowDim:ℝ) := by nlinarith only [hnear,hdim']
  have hk : (k : ℝ) * D.b ^ 4 ≤ (104 : ℝ) * (D.rowDim : ℝ) := by
    have h : (k : ℝ) * D.b ^ 4 ≤
        ((104 : ℝ) / D.b ^ 4 * (D.rowDim : ℝ)) * D.b ^ 4 :=
      mul_le_mul_of_nonneg_right hnear' (show 0 ≤ D.b ^ 4 by positivity)
    have heq : ((104 : ℝ) / D.b ^ 4 * (D.rowDim : ℝ)) * D.b ^ 4 =
        (104 : ℝ) * (D.rowDim : ℝ) := by
      field_simp [hb0.ne'] <;> ring
    exact h.trans heq.le
  have hq : (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*D.logB+finrank ℂ D.Column := by
    simpa [Data.b] using ht
  have hell : 64≤D.logB := D.le_of_hasLogBound
  have hL : 1≤L := by dsimp [L]; exact D.le_of_hasLogBound
  have hbudget : 0≤D.budget := (HasLogBound.pos D).le
  have hH := m25_raw_main_height_abs P D
  obtain ⟨hn0,h12,hB⟩ := m23_aggregate_twelve D.b D.logB (finrank ℂ D.Column)
    D.rowDim n k t.card L D.mainHeight δ ((k:ℝ)*(D.b^3/4)) 0 D.budget hb hd0 hc hell hL
    hbudget rfl hdim' (by positivity) hk hq le_rfl hH (by simp)
  have hn0' : 0<n := by exact_mod_cast hn0
  refine ⟨t,n,k,y,V,δ,Q,g,hn0',hdim.symm,hi,hn,hy,hq,hnear,rfl,hI,rfl,hfull,hprice,?_,?_⟩
  · dsimp [L] at h12
    nlinarith only [h12]
  · dsimp [L] at hB
    nlinarith only [hB]

/-- All three registered supplier interfaces from the common witness
predicate. J is exactly 2δ in the aggregate, and zero in the defect
completion price. No extra copy of the index cost enters either. -/
theorem m25_suppliers_of_common
    (h : ∀ (P : Parameters) (D : Data P), PaidStrongCompletion D) :
    FullQuotientSupplier ∧ FullAggregateSupplier ∧ FullDefectSupplier := by
  refine ⟨?_,?_,?_⟩
  · intro P D
    obtain ⟨t,n,k,y,V,δ,Q,g,hn,hk,hi,hr,hy,hq,hnear,hδ,hI,hV,hfull,hprice,h12,hB⟩ := h P D
    exact ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,hV.le,hfull,by nlinarith only [hprice,hB]⟩
  · intro P D
    obtain ⟨t,n,k,y,V,δ,Q,g,hn,hk,hi,hr,hy,hq,hnear,hδ,hI,hV,hfull,hprice,h12,hB⟩ := h P D
    refine ⟨n,k,y,V,δ,2*δ,Q,g,hn,hk,hi,hI,?_,hfull,?_⟩
    · linarith only [hV]
    · nlinarith only [hprice,hB]
  · intro P D
    obtain ⟨t,n,k,y,V,δ,Q,g,hn,hk,hi,hr,hy,hq,hnear,hδ,hI,hV,hfull,hprice,h12,hB⟩ := h P D
    refine ⟨n,k,y,V,δ,D.b^3/4,0,⟨hn,hk,hi,hI,hV.le,
      m25_defect_of_paid_quotient P D n k y V δ Q g hfull hprice⟩,?_⟩
    simpa using hB

/-- The actual paired height lower bound and the paid worst-case defect
budget imply the stronger remainder upper, with the original selected
family and the same index cost. No circular use of a star bound. -/
theorem m25_star_twelve_of_common (P : Parameters) (D : Data P)
    (h : PaidStrongCompletion D) : D.m*D.remainder≤12*(D.logB*D.budget) := by
  obtain ⟨t,n,k,y,V,δ,Q,g,hn,hk,hi,hr,hy,hq,hnear,hδ,hI,hV,hfull,hprice,h12,hB⟩ := h
  have hdim : (n:ℝ)+k=D.rowDim := by exact_mod_cast hk
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hl := m25_lower_of_common_quotient P D n k y V δ Q g hfull
  have hs : V+2*δ≤(n:ℝ)*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)+2*δ := by
    linarith only [hV]
  have hupper := S34Plus.aggregate_covolume_budget_cancel (n:ℝ) D.rowDim k D.mainHeight
    (D.logB*D.budget) V δ Q g (2*δ) (D.m*D.remainder) hdim hs hl
  apply (mul_le_mul_iff_right₀ hn').mp
  nlinarith only [hupper,hprice,h12]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
