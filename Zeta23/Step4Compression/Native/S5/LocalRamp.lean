import Zeta23.Step4Compression.Native.S5.GreenInverse
import Zeta23.Step4Compression.Native.S5.LocalHistory
import Zeta23.Step4Compression.Native.S5.BackgroundCancellation

noncomputable section
open Real Set Filter MeasureTheory Finset
open scoped BigOperators
open Zeta23.CCM Zeta23.OPICAFollowup Zeta23.OPICARound6.PrimeDeficit
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

/-- Fixed-order iteration on the literal source family. -/
theorem source_order_iterate (j : ℕ) :
    (sourceDifferential^[j]) (sourceOrderFamily 0)=sourceOrderFamily j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, sourceFamily_succ]

/-- Same inclusive history as the original field, with its zero index removed. -/
theorem prime_field_history_Icc (d : ℕ) (T t : ℝ) (ht : t≤T) :
    primeFieldFamily d t =
      ∑ n ∈ Icc 1 (nativeHistoryCutoff UniversalSinc.fixedScale T),
        nativePrimeCoefficient n*sourceOrderFamily d (t-log n) := by
  rw [primeFieldFamily_history d ht]
  let N := nativeHistoryCutoff UniversalSinc.fixedScale T
  have hs : Finset.range (N+1)=insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  change (∑ n ∈ Finset.range (N+1),nativePrimeCoefficient n*sourceOrderFamily d (t-log n))=_
  rw [hs, sum_insert (by simp)]
  simp [N, nativePrimeCoefficient]

/-- Integrate a finite family of translated Green kernels against the
literal differential source. Compact support pays every integral before
any exchange. Coefficients and index set are completely arbitrary. -/
theorem finite_green_source_eval (j : ℕ) (hj : 1≤j) (S : Finset ℕ)
    (c : ℕ→ℝ) (t : ℝ) :
    Integrable (fun v : ℝ=>sourceOrderFamily j v *
      ∑ n ∈ S,c n*green j (t-v-log n)) ∧
    (∫ v : ℝ,sourceOrderFamily j v *
      ∑ n ∈ S,c n*green j (t-v-log n)) =
      ∑ n ∈ S,c n*sourceOrderFamily 0 (t-log n) := by
  have h (n : ℕ) := green_inverse_compact_infty j (sourceOrderFamily 0) hj
    (sourceFamily_contDiff 0) (sourceFamily_hasCompactSupport 0) (t-log n)
  have hi (n : ℕ) : Integrable (fun v : ℝ=>
      c n*(green j ((t-log n)-v)*sourceOrderFamily j v)) := by
    have hh := (h n).1
    rw [source_order_iterate] at hh
    exact hh.const_mul _
  have he : (fun v : ℝ=>sourceOrderFamily j v *
      ∑ n ∈ S,c n*green j (t-v-log n)) =
      fun v : ℝ=>∑ n ∈ S,c n*(green j ((t-log n)-v)*sourceOrderFamily j v) := by
    funext v
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [show t-v-log (n:ℝ)=t-log (n:ℝ)-v by ring]
    ring
  rw [he]
  refine ⟨integrable_finset_sum _ (fun n _=>hi n),?_⟩
  rw [integral_finsetSum _ (fun n _=>hi n)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_const_mul]
  have hh := (h n).2
  rw [source_order_iterate] at hh
  rw [hh]

def literalRampBackground (t : ℝ) : ℝ :=
  (1+Real.eulerMascheroniConstant-t)*exp (t/2)

theorem literal_ramp_background_legal : background 1 literalRampBackground := by
  refine ⟨Polynomial.C (1+Real.eulerMascheroniConstant)-Polynomial.X,0,?_,by simp,?_⟩
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · intro t
    simp [literalRampBackground]
    ring

/-- All entering atoms in the normalized ramp use a fixed finite horizon.
Additional terms vanish by causality, including the inclusive seam. -/
theorem normalized_ramp_fixed_green_history (u T : ℝ) (hu : u≤T) :
    exp (-u/2)*literalG (exp u) =
      (∑ n ∈ Icc 1 (Nat.floor (exp T)),
        nativePrimeCoefficient n*green 1 (u-log n)) + literalRampBackground u := by
  rw [normalized_ramp_eq_green_sum]
  congr 1
  change (∑ n ∈ Finset.Icc 1 (Nat.floor (exp u)),
    nativePrimeCoefficient n*green 1 (u-log n))=_
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨h1,h2.trans (Nat.floor_mono (Real.exp_le_exp.mpr hu))⟩
  · intro n hn hnot
    have h1 := (Finset.mem_Icc.mp hn).1
    have hN : Nat.floor (exp u)<n := by
      by_contra! hh
      exact hnot (Finset.mem_Icc.mpr ⟨h1,hh⟩)
    have hlt : exp u<(n:ℝ) := Nat.lt_of_floor_lt hN
    have hh := Real.log_lt_log (exp_pos _) hlt
    rw [Real.log_exp] at hh
    simp [green_zero_of_neg 1 _ (sub_neg.mpr hh)]

/-- S5.01g: the actual original prime field equals the order-one
source convolution of the literal normalized ramp. There is no global
integrability assumption on either history or Green tail. -/
theorem native_field_eq_ramp_convolution (t : ℝ) :
    primeFieldFamily 0 t =
      ∫ v : ℝ,sourceOrderFamily 1 v *
        (exp (-(t-v)/2)*literalG (exp (t-v))) := by
  let S := Finset.Icc 1 (nativeHistoryCutoff UniversalSinc.fixedScale t)
  have hfin := finite_green_source_eval 1 le_rfl S nativePrimeCoefficient t
  have hbi : Integrable (fun v : ℝ=>sourceOrderFamily 1 v*literalRampBackground (t-v)) :=
    ((sourceFamily_contDiff 1).continuous.mul
      ((background_continuous literal_ramp_background_legal).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (sourceFamily_hasCompactSupport 1).mul_right
  have he : (fun v : ℝ=>sourceOrderFamily 1 v*
      (exp (-(t-v)/2)*literalG (exp (t-v)))) =
      fun v : ℝ=>sourceOrderFamily 1 v*
        (∑ n ∈ S,nativePrimeCoefficient n*green 1 (t-v-log n))+
        sourceOrderFamily 1 v*literalRampBackground (t-v) := by
    funext v
    by_cases hv : v∈Set.Icc (-UniversalSinc.fixedScale) UniversalSinc.fixedScale
    · have hT : t-v≤t+UniversalSinc.fixedScale := by linarith [hv.1]
      rw [normalized_ramp_fixed_green_history (t-v) _ hT]
      change sourceOrderFamily 1 v *
          ((∑ n ∈ S,nativePrimeCoefficient n*green 1 (t-v-log n))+
          literalRampBackground (t-v))=_
      ring
    · simp [sourceFamily_supported 1 v hv]
  rw [he,integral_add hfin.1 hbi,hfin.2,
    background_killed_by_source 1 literalRampBackground le_rfl
      literal_ramp_background_legal t,add_zero]
  exact prime_field_history_Icc 0 t t le_rfl

/-- Continuity and exact support force the closed right endpoint to be zero.
This pays the boundary term when a local atom equals the lower cutoff. -/
theorem source_family_zero_at_or_after_right (d : ℕ) (v : ℝ)
    (hv : UniversalSinc.fixedScale≤v) : sourceOrderFamily d v=0 := by
  have hc : IsClosed {x : ℝ | sourceOrderFamily d x=0} :=
    isClosed_eq (sourceFamily_contDiff d).continuous continuous_const
  have hs : Ioi UniversalSinc.fixedScale ⊆ {x : ℝ | sourceOrderFamily d x=0} := by
    intro x hx
    apply sourceFamily_supported d
    intro hmem
    exact (not_le_of_gt hx) hmem.2
  have hv' : v∈closure (Ioi UniversalSinc.fixedScale) := by
    rw [closure_Ioi]
    exact hv
  exact closure_minimal hs hc hv'

end Zeta23.Step4Compression.Native.S5
