import Zeta23.Step4Compression.Native.S5.LocalRamp
import Zeta23.Step4Compression.Native.S5Prefix.QuotientBounds

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators
open Zeta23.CCM Zeta23.OPICAFollowup Zeta23.OPICARound6.PrimeDeficit
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

theorem background_finset_sum (j : ℕ) {ι : Type*} (S : Finset ι)
    (F : ι→ℝ→ℝ) (h : ∀ i∈S,background j (F i)) :
    background j (fun t=>∑ i ∈ S,F i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using background_zero j
  | @insert i S hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun k hk=>h k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.sum_insert hi] using background_add h₁ h₂

/-- All earlier entering terms are exact exponential modes, with the
original normalization and every prime-power coefficient retained. -/
theorem first_local_ramp_background (X : ℝ) (hX : admissibleX X) :
    ∃ B : ℝ→ℝ,background 1 B ∧
      ∀ t∈Set.Icc (log (firstScale X)) (log X),
        localRamp 1 X t-B t=exp (-t/2)*literalG (exp t) := by
  let S := Finset.Icc 1 (Nat.floor X)
  let F (n : ℕ) (t : ℝ) := if firstScale X<(n:ℝ) then 0 else
    exp (t/2)*(nativePrimeCoefficient n*exp (-log (n:ℝ)/2))+
    exp (-t/2)*(-nativePrimeCoefficient n*exp (log (n:ℝ)/2))
  have hF (n : ℕ) : background 1 (F n) := by
    by_cases hn : firstScale X<(n:ℝ)
    · simpa [F,hn] using background_zero 1
    · refine ⟨Polynomial.C (nativePrimeCoefficient n*exp (-log (n:ℝ)/2)),
        Polynomial.C (-nativePrimeCoefficient n*exp (log (n:ℝ)/2)),
        by rw [Polynomial.natDegree_C]; omega, by rw [Polynomial.natDegree_C]; omega,?_⟩
      intro t
      simp [F,hn]
  let B : ℝ→ℝ := fun t=>-(literalRampBackground t+∑ n ∈ S,F n t)
  refine ⟨B,background_neg (background_add literal_ramp_background_legal
    (background_finset_sum 1 S F (fun n _=>hF n))),?_⟩
  intro t ht
  have hX0 : 0<X := (exp_pos _).trans_le hX.1
  have hA0 : 0<firstScale X := by linarith [hX.2]
  have hfull := normalized_ramp_fixed_green_history t (log X) ht.2
  rw [Real.exp_log hX0] at hfull
  have hlocal := local_ramp_fixed_history 1 X t hX0 ht.2
  have hsum : (∑ n ∈ S,nativePrimeCoefficient n*green 1 (t-log n))=
      localRamp 1 X t+∑ n ∈ S,F n t := by
    rw [hlocal,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : firstScale X<(n:ℝ)
    · simp [F,h,nativePrimeCoefficient]
    · have hn0 : 0<(n:ℝ) := by
        exact_mod_cast (show 0<n from (Finset.mem_Icc.mp hn).1)
      have hl := (Real.log_le_log hn0 (le_of_not_gt h)).trans ht.1
      rw [show green 1 (t-log (n:ℝ))=causalGreenOne (t-log n) by rfl,
        causalGreenOne,if_pos (sub_nonneg.mpr hl)]
      simp only [F,h,if_false,zero_add]
      rw [show (t-log (n:ℝ))/2=t/2+(-log (n:ℝ)/2) by ring,Real.exp_add,
        show -(t-log (n:ℝ))/2= -t/2+log (n:ℝ)/2 by ring,Real.exp_add]
      ring
  change exp (-t/2)*literalG (exp t)=
    (∑ n ∈ S,nativePrimeCoefficient n*green 1 (t-log n))+literalRampBackground t at hfull
  rw [hsum] at hfull
  dsimp [B]
  linarith only [hfull]

theorem green_zero_of_nonpos (j : ℕ) (hj : 1≤j) (s : ℝ)
    (hs : s≤0) : green j s=0 := by
  rcases hs.lt_or_eq with h|rfl
  · exact green_zero_of_neg j _ h
  · exact (causal_green_nonneg_monotone j hj).2.1

theorem green_successor_integral (j : ℕ) (hj : 1≤j) (s : ℝ)
    (hs : 0 ≤ s) :
    green (j+1) s=∫ v in (0:ℝ)..s,green 1 (s-v)*green j v := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,j=n+1 := ⟨j-1,by omega⟩
  change green (n+2) s=∫ v in (0:ℝ)..s,causalGreenOne (s-v)*green (n+1) v
  simp only [green, if_pos hs]

/-- Reflection of the bounded convolution interval. No global
integrability or unbounded Fubini exchange is used. -/
theorem green_successor_integral_comm (j : ℕ) (hj : 1≤j) (s : ℝ)
    (hs : 0 ≤ s) :
    green (j+1) s=∫ v in (0:ℝ)..s,green j (s-v)*green 1 v := by
  let f (v : ℝ) := green 1 (s-v)*green j v
  rw [green_successor_integral j hj s hs]
  change (∫ v in (0:ℝ)..s,f v)=_
  have h := intervalIntegral.integral_comp_sub_left f (a:=0) (b:=s) s
  rw [sub_self,sub_zero] at h
  rw [←h]
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp [f]
  rw [show s-(s-v)=v by ring,mul_comm]

/-- Generic translation of a causal atom on a finite local interval.
The hypotheses explicitly retain the old-history cutoff and the zero
endpoint of both Green powers. -/
theorem translated_causal_atom (j l : ℕ) (hj : 1≤j) (hl : 1≤l)
    (U c t : ℝ) (hUc : U≤c) (hUt : U≤t) :
    (∫ u in U..t,green j (t-u)*green l (u-c))=
      ∫ v in (0:ℝ)..max (t-c) 0,green j (t-c-v)*green l v := by
  let f (u : ℝ) := green j (t-u)*green l (u-c)
  have hc : Continuous f := by
    exact (((causal_green_nonneg_monotone j hj).1.comp
      (continuous_const.sub continuous_id)).mul
      ((causal_green_nonneg_monotone l hl).1.comp
        (continuous_id.sub continuous_const)))
  have hz (v : ℝ) (hv : v≤c) : f v=0 := by
    simp [f,green_zero_of_nonpos l hl _ (sub_nonpos.mpr hv)]
  by_cases ht : t≤c
  · rw [max_eq_right (sub_nonpos.mpr ht)]
    have he : (∫ u in U..t,f u)=0 := by
      calc
        _ = ∫ u in U..t,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro v hv
          rw [Set.uIcc_of_le hUt] at hv
          exact hz v (hv.2.trans ht)
        _ = 0 := by simp
    simpa [f] using he
  · have hct : c≤t := le_of_lt (lt_of_not_ge ht)
    rw [max_eq_left (sub_nonneg.mpr hct)]
    have hzero : (∫ u in U..c,f u)=0 := by
      calc
        _ = ∫ u in U..c,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro v hv
          rw [Set.uIcc_of_le hUc] at hv
          exact hz v hv.2
        _ = 0 := by simp
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable U c) (hc.intervalIntegrable c t)
    rw [hzero,zero_add] at hadd
    change (∫ u in U..t,f u)=_
    rw [←hadd]
    let g (v : ℝ) := green j (t-c-v)*green l v
    have htranslate := intervalIntegral.integral_comp_sub_right g (a:=c) (b:=t) c
    rw [sub_self] at htranslate
    rw [←htranslate]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp [f,g]
    rw [show t-c-(v-c)=t-v by ring]

private theorem green_atom_successor (j : ℕ) (hj : 1≤j)
    (U c t : ℝ) (hUc : U≤c) (hUt : U≤t) :
    (∫ u in U..t,green 1 (t-u)*green j (u-c))=green (j+1) (t-c) := by
  rw [translated_causal_atom 1 j le_rfl hj U c t hUc hUt]
  by_cases ht : c≤t
  · rw [max_eq_left (sub_nonneg.mpr ht),←green_successor_integral j hj _ (sub_nonneg.mpr ht)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),intervalIntegral.integral_same,
      green_zero_of_nonpos (j+1) (by omega) _ (sub_nonpos.mpr (le_of_not_ge ht))]

private theorem green_atom_successor_comm (j : ℕ) (hj : 1≤j)
    (U c t : ℝ) (hUc : U≤c) (hUt : U≤t) :
    (∫ u in U..t,green j (t-u)*green 1 (u-c))=green (j+1) (t-c) := by
  rw [translated_causal_atom j 1 hj le_rfl U c t hUc hUt]
  by_cases ht : c≤t
  · rw [max_eq_left (sub_nonneg.mpr ht),←green_successor_integral_comm j hj _ (sub_nonneg.mpr ht)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),intervalIntegral.integral_same,
      green_zero_of_nonpos (j+1) (by omega) _ (sub_nonpos.mpr (le_of_not_ge ht))]

private theorem local_ramp_convolution_of_atoms (j l r : ℕ) (hj : 1≤j)
    (hl : 1≤l) (X t : ℝ) (hX : admissibleX X)
    (ht : t∈Set.Icc (log (firstScale X)) (log X))
    (hAtom : ∀ c≥log (firstScale X),
      (∫ u in log (firstScale X)..t,green j (t-u)*green l (u-c))=
        green r (t-c)) :
    localRamp r X t=∫ u in log (firstScale X)..t,green j (t-u)*localRamp l X u := by
  classical
  let U := log (firstScale X)
  let S := Finset.Icc 1 (Nat.floor X)
  let c (n : ℕ) : ℝ := if firstScale X<(n:ℝ) then nativePrimeCoefficient n else 0
  have hX0 : 0<X := (exp_pos _).trans_le hX.1
  have hA0 : 0<firstScale X := by linarith [hX.2]
  have hhist (i : ℕ) (u : ℝ) (hu : u≤log X) :
      localRamp i X u=∑ n ∈ S,c n*green i (u-log n) := by
    rw [local_ramp_fixed_history i X u hX0 hu]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : firstScale X<(n:ℝ) <;> simp [c,h,nativePrimeCoefficient]
  rw [hhist r t ht.2]
  have he : (∫ u in U..t,green j (t-u)*localRamp l X u)=
      ∫ u in U..t,∑ n ∈ S,c n*(green j (t-u)*green l (u-log n)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht.1] at hu
    change green j (t-u)*localRamp l X u=_
    rw [hhist l u (hu.2.trans ht.2),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [he,intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_const_mul]
    by_cases h : firstScale X<(n:ℝ)
    · rw [hAtom (log n) (Real.log_le_log hA0 h.le)]
    · simp [c,h]
  · intro n hn
    exact (continuous_const.mul
      (((causal_green_nonneg_monotone j hj).1.comp
        (continuous_const.sub continuous_id)).mul
        ((causal_green_nonneg_monotone l hl).1.comp
          (continuous_id.sub continuous_const)))).intervalIntegrable _ _

/-- A direct bounded-interval recurrence useful for induction. -/
theorem local_ramp_successor_volterra (j : ℕ) (X t : ℝ)
    (hj : 1≤j) (hX : admissibleX X)
    (ht : t∈Set.Icc (log (firstScale X)) (log X)) :
    localRamp (j+1) X t=
      ∫ u in log (firstScale X)..t,green 1 (t-u)*localRamp j X u :=
  local_ramp_convolution_of_atoms 1 j (j+1) le_rfl hj X t hX ht
    (fun c hc=>green_atom_successor j hj _ c t hc ht.1)

/-- The literal direct order-(j−1) transport in S5.04a, without an
unbounded convolution or infinite prime history. -/
theorem local_green_volterra_transport (j : ℕ) (X t : ℝ)
    (hj : 1≤j) (hX : admissibleX X)
    (ht : t∈Set.Icc (log (firstScale X)) (log X)) :
    localRamp (j+1) X t=
      ∫ u in log (firstScale X)..t,green j (t-u)*localRamp 1 X u :=
  local_ramp_convolution_of_atoms j 1 (j+1) hj le_rfl X t hX ht
    (fun c hc=>green_atom_successor_comm j hj _ c t hc ht.1)

end Zeta23.Step4Compression.Native.S5
