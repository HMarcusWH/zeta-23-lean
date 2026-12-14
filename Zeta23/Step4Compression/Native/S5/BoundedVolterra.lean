import Zeta23.Step4Compression.Native.S5.LocalVolterra
import Zeta23.Step4Compression.Native.S5.RealBackground
import Zeta23.Step4Compression.Native.S5.GreenEnvelope
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Real Set Filter MeasureTheory
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
open Zeta23.OPICARound6.PrimeDeficit
namespace Zeta23.Step4Compression.Native.S5

private theorem integral_vanishes_on_interval (f : ℝ→ℝ) (a b : ℝ)
    (hab : a≤b) (h : ∀ t∈Icc a b,f t=0) :
    (∫ t in a..b,f t)=0 := by
  calc
    _ = ∫ t in a..b,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact h t (by simpa only [uIcc_of_le hab] using ht)
    _ = 0 := by simp

/-- Bounded simplex associativity. The sole interchange is on a compact
rectangle equipped with two finite restricted Lebesgue measures.
The middle kernel's causal support removes both surplus triangles. -/
theorem bounded_volterra_associative (f g h : ℝ→ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hzero : ∀ x≤0,g x=0) (s : ℝ) (hs : 0 ≤ s) :
    (∫ v in (0:ℝ)..s,f (s-v)*(∫ u in (0:ℝ)..v,g (v-u)*h u))=
      ∫ u in (0:ℝ)..s,(∫ v in (0:ℝ)..(s-u),f (s-u-v)*g v)*h u := by
  let F (v u : ℝ) := f (s-v)*g (v-u)*h u
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ×ℝ=>f (s-p.1)*g (p.1-p.2)*h p.2)
    exact ((hf.comp (continuous_const.sub continuous_fst)).mul
      (hg.comp (continuous_fst.sub continuous_snd))).mul (hh.comp continuous_snd)
  let μ : Measure ℝ := volume.restrict (Icc 0 s)
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    dsimp [μ]
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hswap : (∫ v in (0:ℝ)..s,∫ u in (0:ℝ)..s,F v u)=
      ∫ u in (0:ℝ)..s,∫ v in (0:ℝ)..s,F v u := by
    simp_rw [intervalIntegral.integral_of_le hs,←integral_Icc_eq_integral_Ioc]
    exact integral_integral_swap hi
  calc
    _ = ∫ v in (0:ℝ)..s,∫ u in (0:ℝ)..s,F v u := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hs] at hv
      let J (u : ℝ) := g (v-u)*h u
      have hJ : Continuous J := (hg.comp (continuous_const.sub continuous_id)).mul hh
      have hvan : (∫ u in v..s,J u)=0 :=
        integral_vanishes_on_interval J v s hv.2
          (fun u hu=>by simp [J,hzero (v-u) (sub_nonpos.mpr hu.1)])
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hJ.intervalIntegrable (μ := volume) 0 v) (hJ.intervalIntegrable (μ := volume) v s)
      rw [hvan,add_zero] at hadd
      change f (s-v)*(∫ u in (0:ℝ)..v,J u)=∫ u in (0:ℝ)..s,F v u
      rw [hadd,←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp [J,F]
      ring
    _ = ∫ u in (0:ℝ)..s,∫ v in (0:ℝ)..s,F v u := hswap
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hs] at hu
      let J (w : ℝ) := f (s-u-w)*g w*h u
      have hJ : Continuous J := ((hf.comp (continuous_const.sub continuous_id)).mul hg).mul
        continuous_const
      have htranslate := intervalIntegral.integral_comp_sub_right J (a:=0) (b:=s) u
      rw [zero_sub] at htranslate
      have hF : (∫ v in (0:ℝ)..s,F v u)=∫ v in (0:ℝ)..s,J (v-u) := by
        apply intervalIntegral.integral_congr
        intro v hv
        dsimp [F,J]
        rw [show s-u-(v-u)=s-v by ring]
      change (∫ v in (0:ℝ)..s,F v u)=(∫ v in (0:ℝ)..(s-u),f (s-u-v)*g v)*h u
      rw [hF,htranslate]
      have hvan : (∫ w in (-u)..0,J w)=0 :=
        integral_vanishes_on_interval J (-u) 0 (by linarith [hu.1])
          (fun w hw=>by simp [J,hzero w hw.2])
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hJ.intervalIntegrable (μ := volume) (-u) 0)
        (hJ.intervalIntegrable (μ := volume) 0 (s-u))
      rw [hvan,zero_add] at hadd
      rw [←hadd,←intervalIntegral.integral_mul_const]

theorem green_add_volterra (j k : ℕ) (hj : 1≤j) (hk : 1≤k) :
    ∀ s≥0,green (j+k) s=∫ u in (0:ℝ)..s,green j (s-u)*green k u := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,j=n+1 := ⟨j-1,by omega⟩
  induction n with
  | zero =>
    intro s hs
    simpa [Nat.add_comm] using green_successor_integral k hk s hs
  | succ n ih =>
    intro s hs
    have hc1 := (causal_green_nonneg_monotone 1 le_rfl).1
    have hcn := (causal_green_nonneg_monotone (n+1) (by omega)).1
    have hck := (causal_green_nonneg_monotone k hk).1
    have h := bounded_volterra_associative (green 1) (green (n+1)) (green k)
      hc1 hcn hck (fun x hx=>green_zero_of_nonpos _ (by omega) x hx) s hs
    have heq : green (n+1+1+k) s=
        ∫ v in (0:ℝ)..s,green 1 (s-v)*
          (∫ u in (0:ℝ)..v,green (n+1) (v-u)*green k u) := by
      rw [show n+1+1+k=(n+1+k)+1 by omega,
        green_successor_integral (n+1+k) (by omega) s hs]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hs] at hv
      exact congrArg (fun z : ℝ => green 1 (s-v) * z) (ih (by omega) v hv.1)
    rw [heq,h]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs] at hu
    exact congrArg (fun z : ℝ => z * green k u)
      (green_successor_integral (n+1) (by omega) (s-u) (sub_nonneg.mpr hu.2)).symm

/-- S5.01b: continuity, support, nonnegativity, the factorial envelope,
and the actual additive Volterra composition. No global L1 assertion. -/
theorem causal_green_pow (j : ℕ) (hj : 1≤j) :
    Continuous (green j) ∧ (∀ s : ℝ,0≤green j s) ∧
    (∀ s≤0,green j s=0) ∧
    (∀ s≥0,green j s≤exp (s/2)*s^(j-1)/((j-1).factorial:ℝ)) ∧
    ∀ k : ℕ,1≤k→∀ s≥0,
      green (j+k) s=∫ u in (0:ℝ)..s,green j (s-u)*green k u := by
  obtain ⟨hc,hz,hn,hm⟩ := causal_green_nonneg_monotone j hj
  exact ⟨hc,hn,green_zero_of_nonpos j hj,causal_green_pow_bound j hj,
    fun k hk=>green_add_volterra j k hj hk⟩

private theorem shifted_volterra (f g : ℝ→ℝ) (U t : ℝ) :
    (∫ u in U..t,f (t-u)*g u)=
      ∫ w in (0:ℝ)..(t-U),f (t-U-w)*g (U+w) := by
  let F (u : ℝ) := f (t-u)*g u
  have h := intervalIntegral.integral_comp_add_right F (a:=0) (b:=t-U) U
  rw [zero_add,sub_add_cancel] at h
  rw [←h]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp [F]
  rw [show t-(u+U)=t-U-u by ring,add_comm u U]

/-- Every iterated background primitive is a single entire legal
background. The induction uses compact associativity, not a series
expansion of a moving history. -/
theorem background_green_power_primitive (j l : ℕ) (hj : 1≤j)
    (U : ℝ) (B : ℝ→ℝ) (hB : background l B) :
    ∃ C : ℝ→ℝ,background (l+j) C ∧
      ∀ t≥U,C t=∫ u in U..t,green j (t-u)*B u := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,j=n+1 := ⟨j-1,by omega⟩
  induction n with
  | zero =>
    simpa using background_green_one_primitive l U B hB
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := ih (by omega)
    obtain ⟨D,hD,hd⟩ := background_green_one_primitive (l+(n+1)) U C hC
    refine ⟨D,by simpa only [Nat.add_assoc] using hD,fun t ht=>?_⟩
    rw [hd t ht,shifted_volterra (green 1) C U t,
      shifted_volterra (green (n+1+1)) B U t]
    let s := t-U
    have hs : 0 ≤ s := sub_nonneg.mpr ht
    let H (u : ℝ) := B (U+u)
    have hH : Continuous H :=
      (background_continuous hB).comp (continuous_const.add continuous_id)
    have he : (∫ v in (0:ℝ)..s,green 1 (s-v)*C (U+v))=
      ∫ v in (0:ℝ)..s,green 1 (s-v)*
        (∫ u in (0:ℝ)..v,green (n+1) (v-u)*H u) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hs] at hv
      apply congrArg (fun z : ℝ => green 1 (s-v) * z)
      refine (hc (U+v) (by linarith [hv.1])).trans ?_
      simpa only [add_sub_cancel_left, H] using shifted_volterra (green (n+1)) B U (U+v)
    change (∫ v in (0:ℝ)..s,green 1 (s-v)*C (U+v))=
      ∫ u in (0:ℝ)..s,green (n+1+1) (s-u)*H u
    rw [he,bounded_volterra_associative (green 1) (green (n+1)) H
      (causal_green_nonneg_monotone 1 le_rfl).1
      (causal_green_nonneg_monotone (n+1) (by omega)).1 hH
      (fun x hx=>green_zero_of_nonpos _ (by omega) x hx) s hs]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs] at hu
    exact congrArg (fun z : ℝ => z * H u)
      (green_successor_integral (n+1) (by omega) (s-u) (sub_nonneg.mpr hu.2)).symm

/-- S5.04a: the actual order-j residual is precisely the Volterra
primitive of the normalized literal ramp, after subtracting one legal
background transported from the first order. -/
theorem local_green_volterra_transport_complete (j : ℕ) (X : ℝ)
    (hj : 2≤j) (hX : admissibleX X) :
    ∃ B₁ Bⱼ : ℝ→ℝ,background 1 B₁ ∧ background j Bⱼ ∧
      ∀ t∈Icc (log (firstScale X)) (log X),
        localRamp 1 X t-B₁ t=exp (-t/2)*literalG (exp t) ∧
        localRamp j X t=(∫ u in log (firstScale X)..t,
          green (j-1) (t-u)*localRamp 1 X u) ∧
        Bⱼ t=(∫ u in log (firstScale X)..t,green (j-1) (t-u)*B₁ u) ∧
        localRamp j X t-Bⱼ t=(∫ u in log (firstScale X)..t,
          green (j-1) (t-u)*(exp (-u/2)*literalG (exp u))) := by
  obtain ⟨B,hB,hFirst⟩ := first_local_ramp_background X hX
  let U := log (firstScale X)
  let T := log X
  have hj' : 1≤j-1 := by omega
  obtain ⟨C,hC,hc⟩ := background_green_power_primitive (j-1) 1 hj' U B hB
  have hdim : 1+(j-1)=j := by omega
  rw [hdim] at hC
  refine ⟨B,C,hB,hC,fun t ht=>?_⟩
  have hL := local_green_volterra_transport (j-1) X t hj' hX ht
  rw [Nat.sub_add_cancel (by omega : 1≤j)] at hL
  have hCb := hc t ht.1
  refine ⟨hFirst t ht,hL,hCb,?_⟩
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hg : Continuous (fun u : ℝ=>green (j-1) (t-u)) :=
    (causal_green_nonneg_monotone _ hj').1.comp (continuous_const.sub continuous_id)
  have hLcont : ContinuousOn (localRamp 1 X) (Icc U t) :=
    (local_ramp_continuous_on 1 X le_rfl hX0).mono (fun u hu=>hu.2.trans ht.2)
  have hi₁ : IntervalIntegrable (fun u=>green (j-1) (t-u)*localRamp 1 X u) volume U t :=
    (hg.continuousOn.mul hLcont).intervalIntegrable_of_Icc ht.1
  have hi₂ : IntervalIntegrable (fun u=>green (j-1) (t-u)*B u) volume U t :=
    (hg.mul (background_continuous hB)).intervalIntegrable _ _
  rw [hL,hCb,←intervalIntegral.integral_sub hi₁ hi₂]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  have hu' : u∈Icc U T := ⟨hu.1,hu.2.trans ht.2⟩
  exact (mul_sub (green (j-1) (t-u)) (localRamp 1 X u) (B u)).symm.trans
    (congrArg (fun z : ℝ => green (j-1) (t-u) * z) (hFirst u hu'))

end Zeta23.Step4Compression.Native.S5
