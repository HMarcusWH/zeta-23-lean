import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M23RankBudget

/-! Source-specific receiving theorem, not the actual rank supplier.
No old spread, row-positive or enough-forms theorem is used. -/
noncomputable section
open Real Finset Module LinearMap Submodule Parameters
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- A direct quotient-rank gain on the literal selected ranges suffices for
the registered exact enough-forms statement. In particular this receiver
has no spectral or theta-lift metric premise. -/
theorem m23_exact_enough_of_paid_gain (P : Parameters) (D : Data P)
    (hc : 0<finrank ℂ D.Column) (hd : 0<D.rowDim) (hb : 1000≤D.b)
    (hdc : (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim)
    (hgain : ∀ t : Finset D.G,
      (finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range):ℝ)<(1-103/D.b^4)*D.rowDim →
      ∃ i∉t, (19/20:ℝ)*((finrank ℂ D.Column:ℝ)/D.rowDim)*
        ((1-103/D.b^4)*D.rowDim-finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range))≤
        (finrank ℂ ↥(⨆ s ∈ insert i t, (D.projectedPoincare s).range):ℝ)-
          finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)) :
    ExactEnough D := by
  classical
  let c : ℝ := finrank ℂ D.Column
  let d : ℝ := D.rowDim
  have hc0 : 0<c := by dsimp [c]; exact_mod_cast hc
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast hd
  let rank (t : Finset D.G) := finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)
  obtain ⟨t,ht,hr⟩ := m23_direct_selection D.G rank D.b c d hb hc0 hd0 hdc hgain
  have hb0 : 0<D.b := by linarith
  have hb2 : (1000000:ℝ)≤D.b^2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 2
    norm_num at h
    exact h
  have hb4 : (120:ℝ)≤D.b^4 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at h
    linarith
  have h6 : 6/D.b^4≤(1/2:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc2 : c≤2*d := by
    have h := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤1-6/D.b^4 by linarith) hc0.le
    have hd' : (1-6/D.b^4)*c≤d := hdc
    linarith only [h,hd']
  have hlog0 : 0≤log D.b := Real.log_nonneg (by linarith)
  have hlog : 2*log D.b≤log (1+D.b^2) := by
    calc
      _ = log (D.b^2) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := Real.log_le_log (by positivity) (by linarith)
  have hlog4 : 4≤log (1+D.b^2) := by
    have he : exp 4=(exp 1)^4 := by rw [← Real.exp_nat_mul]; norm_num
    have h' : (exp 1)^4≤(3:ℝ)^4 :=
      pow_le_pow_left₀ (exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
    have h : exp 4≤1+D.b^2 := by rw [he]; nlinarith
    simpa using Real.log_le_log (exp_pos _) h
  have hcost : (t.card:ℝ)*c≤5*d*log (1+D.b^2) := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0≤d*(40/19:ℝ) by positivity)
    have h' := mul_le_mul_of_nonneg_left hlog4 (show 0≤d/2 by positivity)
    have hlogBig : 0≤d*log (1+D.b^2) := mul_nonneg hd0.le (by linarith only [hlog4])
    nlinarith only [ht,h,h',hc2,hlogBig]
  have hsmall : 104/D.b^4≤4/D.b^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right (show (104:ℝ)≤4*D.b^2 by linarith) (sq_nonneg D.b)
    nlinarith only [h]
  have hnear := (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) hd0.le).trans hr
  exact ⟨hc,hd,t,by simpa [c,d] using hcost,by simpa [d,rank] using hnear⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
