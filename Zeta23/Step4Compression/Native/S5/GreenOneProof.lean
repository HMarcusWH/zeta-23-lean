import Zeta23.Step4Compression.Native.S5.GreenKernel
import Zeta23.Step4Compression.Native.S5.Targets

noncomputable section
open Set Filter Real
open scoped Topology
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5

private def smoothGreenOne (s : ℝ) : ℝ := exp (s/2)-exp (-s/2)
private def smoothGreenOneD (s : ℝ) : ℝ := exp (s/2)/2+exp (-s/2)/2

private theorem smoothGreenOne_derivative (s : ℝ) :
    HasDerivAt smoothGreenOne (smoothGreenOneD s) s := by
  have hp : HasDerivAt (fun x : ℝ => exp (x/2)) (exp (s/2)*(1/2)) s :=
    ((hasDerivAt_id s).div_const 2).exp
  have hm : HasDerivAt (fun x : ℝ => exp (-x/2)) (exp (-s/2)*(-1/2)) s :=
    ((hasDerivAt_id s).neg.div_const 2).exp
  change HasDerivAt (fun x : ℝ => exp (x/2) - exp (-x/2))
    (exp (s/2)/2 + exp (-s/2)/2) s
  rw [show exp (s/2)/2 + exp (-s/2)/2 =
    exp (s/2)*(1/2) - exp (-s/2)*(-1/2) by ring]
  exact hp.sub hm

private theorem smoothGreenOneD_derivative (s : ℝ) :
    HasDerivAt smoothGreenOneD (smoothGreenOne s/4) s := by
  have hp : HasDerivAt (fun x : ℝ => exp (x/2)) (exp (s/2)*(1/2)) s :=
    ((hasDerivAt_id s).div_const 2).exp
  have hm : HasDerivAt (fun x : ℝ => exp (-x/2)) (exp (-s/2)*(-1/2)) s :=
    ((hasDerivAt_id s).neg.div_const 2).exp
  change HasDerivAt (fun x : ℝ => exp (x/2)/2 + exp (-x/2)/2)
    ((exp (s/2) - exp (-s/2))/4) s
  rw [show (exp (s/2) - exp (-s/2))/4 =
    exp (s/2)*(1/2)/2 + exp (-s/2)*(-1/2)/2 by ring]
  exact (hp.div_const 2).add (hm.div_const 2)

private theorem causalGreenOne_eventuallyEq {s : ℝ} (hs : 0<s) :
    causalGreenOne =ᶠ[𝓝 s] smoothGreenOne := by
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact if_pos hx.le

private theorem deriv_causalGreenOne_pos {s : ℝ} (hs : 0<s) :
    deriv causalGreenOne s = smoothGreenOneD s := by
  rw [(causalGreenOne_eventuallyEq hs).deriv_eq,(smoothGreenOne_derivative s).deriv]

theorem causal_green_one :
    Continuous causalGreenOne ∧ Monotone causalGreenOne ∧
    (∀ s : ℝ, 0≤causalGreenOne s) ∧ (∀ s<0, causalGreenOne s=0) ∧
    causalGreenOne 0=0 ∧ HasDerivWithinAt causalGreenOne 1 (Ici 0) 0 ∧
    (∀ s>0, deriv (deriv causalGreenOne) s=causalGreenOne s/4) := by
  refine ⟨causal_green_one_continuous,causal_green_one_mono,causal_green_one_nonneg,
    fun s hs => if_neg (not_le_of_gt hs),causal_green_one_at_zero,?_,?_⟩
  · have h := (smoothGreenOne_derivative 0).hasDerivWithinAt (s:=Ici (0:ℝ))
    have he : causalGreenOne =ᶠ[𝓝[Ici (0:ℝ)] 0] smoothGreenOne := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact if_pos hx
    have hval : smoothGreenOneD 0 = 1 := by norm_num [smoothGreenOneD]
    rw [hval] at h
    exact h.congr_of_eventuallyEq he (by simp [causalGreenOne,smoothGreenOne])
  · intro s hs
    have he : deriv causalGreenOne =ᶠ[𝓝 s] smoothGreenOneD := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact deriv_causalGreenOne_pos hx
    rw [he.deriv_eq,(smoothGreenOneD_derivative s).deriv]
    simp [smoothGreenOne,causalGreenOne,hs.le]

/-- Fixed first-order Green inversion by two genuine integrations by parts.
The lower endpoint is in the vanishing region of the compact source.
The positive branch is used at the right endpoint, not a nonexistent
two-sided derivative of the causal extension. -/
theorem green_one_conv_differential_interval (f : ℝ→ℝ) (h : ContDiff ℝ 2 f)
    (a t : ℝ) (hat : a≤t) (hf : f a=0) (hdf : deriv f a=0) :
    (∫ u in a..t, causalGreenOne (t-u)*(deriv (deriv f) u-f u/4)) = f t := by
  let k := fun u : ℝ => smoothGreenOne (t-u)
  let kd := fun u : ℝ => -smoothGreenOneD (t-u)
  have hK (u : ℝ) : HasDerivAt k (kd u) u := by
    have hk := (smoothGreenOne_derivative (t-u)).comp u ((hasDerivAt_const u t).sub (hasDerivAt_id u))
    change HasDerivAt (fun x : ℝ => smoothGreenOne (t-x)) (-smoothGreenOneD (t-u)) u
    simpa only [Function.comp_def, id_eq, zero_sub, mul_neg, mul_one, neg_neg] using hk
  have hKD (u : ℝ) : HasDerivAt kd (k u/4) u := by
    have hneg : HasDerivAt (fun x : ℝ => -smoothGreenOneD x)
        (-(smoothGreenOne (t-u)/4)) (t-u) :=
      (smoothGreenOneD_derivative (t-u)).fun_neg
    have hk := hneg.comp u ((hasDerivAt_const u t).sub (hasDerivAt_id u))
    change HasDerivAt (fun x : ℝ => -smoothGreenOneD (t-x)) (smoothGreenOne (t-u)/4) u
    simpa only [Function.comp_def, id_eq, zero_sub, mul_neg, mul_one, neg_neg] using hk
  have hD : ContDiff ℝ 1 (deriv f) := h.deriv'
  have hf' : ∀ u, HasDerivAt f (deriv f u) u :=
    fun u => (h.differentiable (by norm_num) u).hasDerivAt
  have hf'' : ∀ u, HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    fun u => (hD.differentiable (by norm_num) u).hasDerivAt
  have hdfc : Continuous (deriv f) := hD.continuous
  have hddfc : Continuous (deriv (deriv f)) := hD.continuous_deriv le_rfl
  have hkc : Continuous k := by unfold k smoothGreenOne; fun_prop
  have hkdc : Continuous kd := by unfold kd smoothGreenOneD; fun_prop
  have I := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=a) (b:=t) (fun u _ => hK u) (fun u _ => hf'' u)
    (hkdc.intervalIntegrable a t) (hddfc.intervalIntegrable a t)
  have II := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=a) (b:=t) (fun u _ => hKD u) (fun u _ => hf' u)
    ((hkc.div_const 4).intervalIntegrable a t) (hdfc.intervalIntegrable a t)
  have he : (∫ u in a..t, causalGreenOne (t-u)*(deriv (deriv f) u-f u/4)) =
      (∫ u in a..t, k u*(deriv (deriv f) u-f u/4)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hut : u≤t := by
      rcases Set.mem_uIcc.mp hu with h | h
      · exact h.2
      · exact h.2.trans hat
    simp [causalGreenOne,k,smoothGreenOne,sub_nonneg.mpr hut]
  rw [he]
  have hkt : k t=0 := by simp [k,smoothGreenOne]
  have hkdt : kd t=-1 := by norm_num [kd,smoothGreenOneD]
  have hsplit : (∫ u in a..t, k u*(deriv (deriv f) u-f u/4)) =
      (∫ u in a..t, k u*deriv (deriv f) u) -
      (∫ u in a..t, (k u/4)*f u) := by
    calc
      _ = ∫ u in a..t, (k u*deriv (deriv f) u) - (k u/4)*f u := by
        apply intervalIntegral.integral_congr
        intro u _
        ring
      _ = _ := intervalIntegral.integral_sub
        ((hkc.mul hddfc).intervalIntegrable a t)
        (((hkc.div_const 4).mul h.continuous).intervalIntegrable a t)
  rw [hsplit,I,II,hkt,hkdt,hf,hdf]
  ring

end Zeta23.Step4Compression.Native.S5
