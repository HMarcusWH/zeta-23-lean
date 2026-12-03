import Zeta23.Step4Compression.Native.S5.GreenJets
import Zeta23.Step4Compression.Native.S5.LocalCost
import Zeta23.OPICAFollowup.NativeSourceFamily

noncomputable section
open Real Set MeasureTheory
open Zeta23.OPICAFollowup
open Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

theorem differential_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (sourceDifferential f) := by
  have hd : ContDiff ℝ ⊤ (deriv f) := hf.deriv'
  exact hd.deriv'.sub (contDiff_const.mul hf)

private theorem differential_smooth_infty {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (sourceDifferential f) := by
  exact (hf.iterate_deriv 2).sub (contDiff_const.mul hf)

theorem differential_compact {f : ℝ→ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (sourceDifferential f) := by
  unfold sourceDifferential
  exact hf.deriv.deriv.sub hf.mul_left

theorem differential_iterate_smooth (n : ℕ) {f : ℝ→ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ ((sourceDifferential^[n]) f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact differential_smooth ih

private theorem differential_iterate_smooth_infty (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) ((sourceDifferential^[n]) f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact differential_smooth_infty ih

theorem differential_iterate_compact (n : ℕ) {f : ℝ→ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport ((sourceDifferential^[n]) f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact differential_compact ih

/-- Two finite integration-by-parts steps, with the two upper endpoint
terms retained and no integrability assumption on an entire Green tail. -/
private theorem finite_green_transfer_infty (h f : ℝ→ℝ) (L t : ℝ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hL : f L=0) (hL' : deriv f L=0) :
    (∫ u in L..t,h (t-u)*sourceDifferential f u)=
      h 0*deriv f t+deriv h 0*f t+
      ∫ u in L..t,sourceDifferential h (t-u)*f u := by
  let q (u : ℝ) := h (t-u)
  let q' (u : ℝ) := -deriv h (t-u)
  let q'' (u : ℝ) := deriv (deriv h) (t-u)
  have hhd := (contDiff_infty_iff_deriv.mp hh).2
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have hq (u : ℝ) : HasDerivAt q (q' u) u := by
    have hu : HasDerivAt (fun x : ℝ => t - x) (-1) u := (hasDerivAt_id u).const_sub t
    have hd := ((hh.differentiable (by simp) (t-u)).hasDerivAt).comp u hu
    refine hd.congr_deriv ?_
    simp [q']
  have hq' (u : ℝ) : HasDerivAt q' (q'' u) u := by
    have hu : HasDerivAt (fun x : ℝ => t - x) (-1) u := (hasDerivAt_id u).const_sub t
    have hd := (((hhd.differentiable (by simp) (t-u)).hasDerivAt).comp u hu).neg
    refine hd.congr_deriv ?_
    simp [q'']
  have hf' (u : ℝ) : HasDerivAt f (deriv f u) u :=
    (hf.differentiable (by simp) u).hasDerivAt
  have hf'' (u : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    (hfd.differentiable (by simp) u).hasDerivAt
  have c1 : Continuous q := hh.continuous.comp (continuous_const.sub continuous_id)
  have c2 : Continuous q' := (hhd.continuous.comp (continuous_const.sub continuous_id)).neg
  have c3 : Continuous q'' :=
    ((contDiff_infty_iff_deriv.mp hhd).2.continuous).comp (continuous_const.sub continuous_id)
  have a := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=q) (u':=q') (v:=deriv f) (v':=deriv (deriv f))
    (fun x _=>hq x) (fun x _=>hf'' x)
    (c2.intervalIntegrable L t) ((contDiff_infty_iff_deriv.mp hfd).2.continuous.intervalIntegrable L t)
  have b := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=q') (u':=q'') (v:=f) (v':=deriv f)
    (fun x _=>hq' x) (fun x _=>hf' x)
    (c3.intervalIntegrable L t) (hfd.continuous.intervalIntegrable L t)
  have e1 : (fun u=>h (t-u)*sourceDifferential f u)=
      fun u=>q u*deriv (deriv f) u-(1/4:ℝ)*(q u*f u) := by
    funext u
    unfold q sourceDifferential
    ring
  have e2 : (fun u=>sourceDifferential h (t-u)*f u)=
      fun u=>q'' u*f u-(1/4:ℝ)*(q u*f u) := by
    funext u
    unfold q q'' sourceDifferential
    ring
  have hi1 : IntervalIntegrable (fun u => q u * deriv (deriv f) u) volume L t :=
    (c1.mul (contDiff_infty_iff_deriv.mp hfd).2.continuous).intervalIntegrable L t
  have hi2 : IntervalIntegrable (fun u => q'' u * f u) volume L t :=
    (c3.mul hf.continuous).intervalIntegrable L t
  have hi3 : IntervalIntegrable (fun u => (1 / 4 : ℝ) * (q u * f u)) volume L t :=
    ((c1.mul hf.continuous).const_mul _).intervalIntegrable L t
  rw [e1, e2, intervalIntegral.integral_sub hi1 hi3,
    intervalIntegral.integral_sub hi2 hi3, a, b]
  simp [q,q',hL,hL']
  ring

theorem finite_green_transfer (h f : ℝ → ℝ) (L t : ℝ)
    (hh : ContDiff ℝ ⊤ h) (hf : ContDiff ℝ ⊤ f)
    (hL : f L = 0) (hL' : deriv f L = 0) :
    (∫ u in L..t, h (t-u) * sourceDifferential f u) =
      h 0 * deriv f t + deriv h 0 * f t +
      ∫ u in L..t, sourceDifferential h (t-u) * f u :=
  finite_green_transfer_infty h f L t (hh.of_le le_top) (hf.of_le le_top) hL hL'

theorem compact_function_zero_before {f : ℝ→ℝ} (hf : HasCompactSupport f) :
    ∃ a : ℝ,∀ u<a,f u=0 := by
  obtain ⟨a,ha⟩ : BddBelow (tsupport f) := hf.bddBelow
  refine ⟨a,fun u hu=>?_⟩
  by_contra hn
  have hm : u∈tsupport f := subset_closure (Function.mem_support.mpr hn)
  exact (not_le_of_gt hu) (ha hm)

/-- Restrict the causal integral to a finite interval. All omitted terms
are literally zero, either by left compact support or by causality. -/
theorem causal_integral_to_finite (j : ℕ) (g h : ℝ→ℝ) (L t : ℝ)
    (hLt : L≤t) (hg : ∀ u<L,g u=0)
    (hh : ∀ s≥0,green j s=h s) :
    (∫ u : ℝ,green j (t-u)*g u)=∫ u in L..t,h (t-u)*g u := by
  have hzero : ∀ u : ℝ,u∉Icc L t → green j (t-u)*g u=0 := by
    intro u hu
    by_cases hL : u<L
    · simp [hg u hL]
    · have ht : t<u := by
        by_contra! h
        exact hu ⟨le_of_not_gt hL,h⟩
      simp [green_zero_of_neg j _ (sub_neg.mpr ht)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hLt]
  apply intervalIntegral.integral_congr
  intro u hu
  have hmem : u∈Icc L t := by simpa [uIcc_of_le hLt] using hu
  change green j (t-u) * g u = h (t-u) * g u
  rw [hh _ (sub_nonneg.mpr hmem.2)]

theorem base_branch_ode :
    sourceDifferential (smoothGreenBranch (Polynomial.C 1) (Polynomial.C (-1))) =
      fun _=>0 := by
  unfold sourceDifferential
  rw [smoothGreenBranch_deriv,smoothGreenBranch_deriv]
  funext s
  norm_num [smoothGreenBranch,modeDerivative,ratEval]
  ring

/-- First-order inverse: the right derivative of K1 is exactly one. -/
private theorem green_one_inverse_infty (f : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (t : ℝ) :
    (∫ u : ℝ,green 1 (t-u)*sourceDifferential f u)=f t := by
  let h := smoothGreenBranch (Polynomial.C 1) (Polynomial.C (-1))
  have hs : ContDiff ℝ (⊤ : ℕ∞) h := (smoothGreenBranch_smooth _ _).of_le le_top
  have hrepr : ∀ s≥0,green 1 s=h s := by
    intro s hs
    simp [green,Zeta23.Step4Compression.Common.causalGreenOne,hs,h,smoothGreenBranch,ratEval,sub_eq_add_neg]
  have h0 : h 0=0 := by simp [h,smoothGreenBranch]
  have h1 : deriv h 0=1 := by
    dsimp [h]
    rw [smoothGreenBranch_deriv]
    norm_num [smoothGreenBranch,modeDerivative]
  obtain ⟨a,ha⟩ := compact_function_zero_before hcompact
  obtain ⟨b,hb⟩ := compact_function_zero_before hcompact.deriv
  obtain ⟨c,hc⟩ := compact_function_zero_before (differential_compact hcompact)
  let L := min (min a b) (min c t)-1
  have hLa : L<a := by dsimp [L]; linarith [min_le_left (min a b) (min c t),min_le_left a b]
  have hLb : L<b := by dsimp [L]; linarith [min_le_left (min a b) (min c t),min_le_right a b]
  have hLc : L<c := by dsimp [L]; linarith [min_le_right (min a b) (min c t),min_le_left c t]
  have hLt : L≤t := by dsimp [L]; linarith [min_le_right (min a b) (min c t),min_le_right c t]
  rw [causal_integral_to_finite 1 (sourceDifferential f) h L t hLt
    (fun u hu=>hc u (hu.trans hLc)) hrepr,
    finite_green_transfer_infty h f L t hs hf (ha L hLa) (hb L hLb),h0,h1]
  have hz : sourceDifferential h=fun _=>0 := base_branch_ode
  rw [hz]
  simp

theorem green_one_inverse (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hcompact : HasCompactSupport f) (t : ℝ) :
    (∫ u : ℝ, green 1 (t-u) * sourceDifferential f u) = f t :=
  green_one_inverse_infty f (hf.of_le le_top) hcompact t

/-- One step down in Green order by actual compact-support integration
by parts. This bypasses any need to interchange an infinite convolution. -/
private theorem green_inverse_step_infty (n : ℕ) (f : ℝ→ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcompact : HasCompactSupport f) (t : ℝ) :
    (∫ u : ℝ,green (n+2) (t-u)*sourceDifferential f u)=
      ∫ u : ℝ,green (n+1) (t-u)*f u := by
  obtain ⟨A,B,hA,hB,hgreen⟩ := green_rational_modes (n+1) (by omega)
  obtain ⟨P,hP,hPe⟩ := exists_rational_exp_primitive (1:ℚ) one_ne_zero n A (by simpa using hA)
  obtain ⟨Q,hQ,hQe⟩ := exists_rational_exp_primitive (-1:ℚ) (by norm_num) n B (by simpa using hB)
  let h := smoothGreenBranch (greenNextA A P Q) (greenNextB B P Q)
  let g := smoothGreenBranch A B
  have hs : ContDiff ℝ (⊤ : ℕ∞) h := (smoothGreenBranch_smooth _ _).of_le le_top
  have hrepr : ∀ s≥0,green (n+2) s=h s := green_rational_step n A B P Q hgreen hPe hQe
  obtain ⟨h0, h1⟩ := next_mode_zero_jets A B P Q hPe hQe
  change h 0 = 0 at h0
  change deriv h 0 = 0 at h1
  have hode : sourceDifferential h=g := by
    funext s
    have hh := congrFun (next_mode_ode A B P Q hPe hQe) s
    change deriv (deriv h) s=g s+(1/4:ℝ)*h s at hh
    unfold sourceDifferential
    linarith only [hh]
  obtain ⟨a,ha⟩ := compact_function_zero_before hcompact
  obtain ⟨b,hb⟩ := compact_function_zero_before hcompact.deriv
  obtain ⟨c,hc⟩ := compact_function_zero_before (differential_compact hcompact)
  let L := min (min a b) (min c t)-1
  have hLa : L<a := by dsimp [L]; linarith [min_le_left (min a b) (min c t),min_le_left a b]
  have hLb : L<b := by dsimp [L]; linarith [min_le_left (min a b) (min c t),min_le_right a b]
  have hLc : L<c := by dsimp [L]; linarith [min_le_right (min a b) (min c t),min_le_left c t]
  have hLt : L≤t := by dsimp [L]; linarith [min_le_right (min a b) (min c t),min_le_right c t]
  rw [causal_integral_to_finite (n+2) (sourceDifferential f) h L t hLt
    (fun u hu=>hc u (hu.trans hLc)) hrepr,
    finite_green_transfer_infty h f L t hs hf (ha L hLa) (hb L hLb),h0,h1,hode,
    causal_integral_to_finite (n+1) f g L t hLt (fun u hu=>ha u (hu.trans hLa)) hgreen]
  ring

theorem green_inverse_step (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ⊤ f) (hcompact : HasCompactSupport f) (t : ℝ) :
    (∫ u : ℝ, green (n+2) (t-u) * sourceDifferential f u) =
      ∫ u : ℝ, green (n+1) (t-u) * f u :=
  green_inverse_step_infty n f (hf.of_le le_top) hcompact t

/-- All fixed orders of the causal Green inverse on smooth compact
support, with integrability inherited from the compact source only. -/
theorem green_inverse_compact_infty (j : ℕ) (f : ℝ→ℝ) (hj : 1≤j)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcompact : HasCompactSupport f) (t : ℝ) :
    Integrable (fun u=>green j (t-u)*((sourceDifferential^[j]) f) u) ∧
      (∫ u : ℝ,green j (t-u)*((sourceDifferential^[j]) f) u)=f t := by
  have hc : Continuous (green j) := (causal_green_nonneg_monotone j hj).1
  refine ⟨((hc.comp (continuous_const.sub continuous_id)).mul
      (differential_iterate_smooth_infty j hf).continuous).integrable_of_hasCompactSupport
      (differential_iterate_compact j hcompact).mul_left,?_⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,j=n+1 := ⟨j-1,by omega⟩
  clear hc hj
  induction n with
  | zero =>
    simpa using green_one_inverse_infty f hf hcompact t
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (green_inverse_step_infty n ((sourceDifferential^[n+1]) f)
      (differential_iterate_smooth_infty (n+1) hf)
      (differential_iterate_compact (n+1) hcompact) t).trans ih

theorem green_inverse_compact (j : ℕ) (f : ℝ→ℝ) (hj : 1≤j)
    (hf : ContDiff ℝ ⊤ f) (hcompact : HasCompactSupport f) (t : ℝ) :
    Integrable (fun u=>green j (t-u)*((sourceDifferential^[j]) f) u) ∧
      (∫ u : ℝ,green j (t-u)*((sourceDifferential^[j]) f) u)=f t :=
  green_inverse_compact_infty j f hj (hf.of_le le_top) hcompact t

end Zeta23.Step4Compression.Native.S5
