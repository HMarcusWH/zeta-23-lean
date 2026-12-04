import Zeta23.Step4Compression.Native.S5.RealBackground
import Zeta23.Step4Compression.Native.S5.BackgroundQuotient
import Zeta23.Step4Compression.Native.S5.WindowRates
import Zeta23.Step4Compression.Native.S5Prefix.PrefixPrice

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
open Zeta23.CCM Zeta23.OPICAFollowup Zeta23.OPICARound6.PrimeDeficit
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

private theorem local_residual_continuous (j : ℕ) (X : ℝ) (B : ℝ→ℝ)
    (hj : 1≤j) (hX : admissibleX X) (hB : background j B) :
    ContinuousOn (fun t=>localRamp j X t-B t) (Iic (log X)) :=
  (local_ramp_continuous_on j X hj ((exp_pos _).trans_le hX.1)).sub
    (background_continuous hB).continuousOn

/-- All orders have one actual legal background on the full observation
interval. The loss is the exact factorial from iterating a bounded
Volterra primitive, not a bound for an infinite history. -/
theorem local_residual_volterra_bound (K : ℝ) (hK : 0≤K)
    (henv : ∀ t : ℝ,log 2≤t →
      |exp (-t/2)*literalG (exp t)|≤K*exp (Zeta23.OPICATerminal.displacement*t))
    (X : ℝ) (hX : admissibleX X) :
    ∀ j : ℕ,1≤j →
      ∃ B : ℝ→ℝ,background j B ∧
        ∀ t∈Icc (log (firstScale X)) (log X),
          |localRamp j X t-B t|≤
            K*exp (Zeta23.OPICATerminal.displacement*log X)*
              exp ((t-log (firstScale X))/2)*(t-log (firstScale X))^(j-1)/
              ((j-1).factorial:ℝ) := by
  let U := log (firstScale X)
  let T := log X
  let C := K*exp (Zeta23.OPICATerminal.displacement*T)
  have hC : 0≤C := mul_nonneg hK (exp_nonneg _)
  have ha := Zeta23.OPICATerminal.displacement_nonneg
  have hU : log 2≤U := Real.log_le_log (by norm_num) hX.2
  have hX0 : 0<X := (exp_pos _).trans_le hX.1
  have hbase (t : ℝ) (ht : t∈Icc U T) :
      |exp (-t/2)*literalG (exp t)|≤C :=
    (henv t (hU.trans ht.1)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 ha)) hK)
  intro j hj
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,j=n+1 := ⟨j-1,by omega⟩
  change ∃ B : ℝ→ℝ,background (n+1) B ∧ ∀ t∈Icc U T,
    |localRamp (n+1) X t-B t|≤C*exp ((t-U)/2)*(t-U)^((n+1)-1)/(((n+1)-1).factorial:ℝ)
  simp only [Nat.add_sub_cancel]
  clear hj
  induction n with
  | zero =>
    obtain ⟨B,hB,hid⟩ := first_local_ramp_background X hX
    refine ⟨B,hB,fun t ht=>?_⟩
    rw [hid t ht]
    have he : 1≤exp ((t-U)/2) := Real.one_le_exp_iff.mpr (by linarith [ht.1])
    simpa using (hbase t ht).trans (by simpa using mul_le_mul_of_nonneg_left he hC)
  | succ n ih =>
    obtain ⟨B,hB,hbound⟩ := ih
    obtain ⟨B',hB',hprim⟩ := background_green_one_primitive (n+1) U B hB
    refine ⟨B',hB',fun t ht=>?_⟩
    let F (u : ℝ) := green 1 (t-u)*(localRamp (n+1) X u-B u)
    let G (u : ℝ) := (C*exp ((t-U)/2)/(n.factorial:ℝ))*(u-U)^n
    have hc1 : Continuous (fun u : ℝ=>green 1 (t-u)) :=
      (causal_green_nonneg_monotone 1 le_rfl).1.comp (continuous_const.sub continuous_id)
    have hsub : Icc U t⊆Iic T := fun u hu=>hu.2.trans ht.2
    have hL : ContinuousOn (localRamp (n+1) X) (Icc U t) :=
      (local_ramp_continuous_on (n+1) X (by omega) hX0).mono hsub
    have hBc : ContinuousOn B (Icc U t) := (background_continuous hB).continuousOn
    have hf : ContinuousOn F (Icc U t) := hc1.continuousOn.mul (hL.sub hBc)
    have hG : Continuous G := by dsimp [G]; fun_prop
    have he : localRamp (n+1+1) X t-B' t=∫ u in U..t,F u := by
      rw [local_ramp_successor_volterra (n+1) X t (by omega) hX ht,
        hprim t ht.1]
      have h₁ : IntervalIntegrable (fun u=>green 1 (t-u)*localRamp (n+1) X u) volume U t :=
        (hc1.continuousOn.mul hL).intervalIntegrable_of_Icc ht.1
      have h₂ : IntervalIntegrable (fun u=>green 1 (t-u)*B u) volume U t :=
        (hc1.mul (background_continuous hB)).intervalIntegrable _ _
      rw [←intervalIntegral.integral_sub h₁ h₂]
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp [F]
      ring
    rw [he]
    have hmono : (∫ u in U..t,|F u|)≤∫ u in U..t,G u := by
      apply intervalIntegral.integral_mono_on ht.1
        (hf.abs.intervalIntegrable_of_Icc ht.1) (hG.intervalIntegrable _ _)
      intro u hu
      have hgu : 0≤green 1 (t-u) := (causal_green_nonneg_monotone 1 le_rfl).2.2.1 _
      have hge : green 1 (t-u)≤exp ((t-u)/2) :=
        causal_green_one_le_exp (sub_nonneg.mpr hu.2)
      have hr := hbound u ⟨hu.1,hu.2.trans ht.2⟩
      dsimp [F]
      rw [abs_mul,abs_of_nonneg hgu]
      calc
        _ ≤ exp ((t-u)/2)*(C*exp ((u-U)/2)*(u-U)^n/(n.factorial:ℝ)) :=
          mul_le_mul hge hr (abs_nonneg _) (exp_nonneg _)
        _ = G u := by
          dsimp [G]
          have hexp : exp ((t-u)/2)*exp ((u-U)/2)=exp ((t-U)/2) := by
            rw [←Real.exp_add]; congr 1 <;> ring
          calc
            _ = C*(exp ((t-u)/2)*exp ((u-U)/2))*(u-U)^n/(n.factorial:ℝ) := by ring
            _ = _ := by rw [hexp]; ring
    have hpow : (∫ u in U..t,(u-U)^n)=(t-U)^(n+1)/((n:ℝ)+1) := by
      rw [intervalIntegral.integral_comp_sub_right (fun v : ℝ=>v^n),sub_self,integral_pow]
      simp
    have hGint : (∫ u in U..t,G u)=
        C*exp ((t-U)/2)*(t-U)^(n+1)/((n+1).factorial:ℝ) := by
      dsimp [G]
      rw [intervalIntegral.integral_const_mul,hpow,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp [show (n.factorial:ℝ)≠0 by positivity,show (n:ℝ)+1≠0 by positivity]
      <;> ring
    exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      (hmono.trans_eq hGint)

theorem local_quotient_of_uniform_residual (j : ℕ) (X C : ℝ)
    (hj : 1≤j) (hX : admissibleX X) (B : ℝ→ℝ) (hB : background j B)
    (h : ∀ t∈Icc (log (firstScale X)) (log X),|localRamp j X t-B t|≤C) :
    localQuotient j X≤(log X-log (firstScale X))*C := by
  let U := log (firstScale X)
  let T := log X
  have hUT : U≤T := log_first_scale_le X hX
  have hi := (local_quotient_cost_finite j X hj ((exp_pos _).trans_le hX.1)).1 B hB
  have hcost := (quotient_l1_nonneg_and_approx j X (localRamp j X)).2.1 B hB
  change localQuotient j X≤(T-U)*C
  calc
    _ ≤ ∫ t in Icc U T,|localRamp j X t-B t| := hcost
    _ ≤ ∫ t in Icc U T,C := by
      apply setIntegral_mono_on hi
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
      exact h
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hUT,
        intervalIntegral.integral_const,smul_eq_mul]

/-- S5.04b: source-only K; fixed-order polynomial/exponential window price.
The first-order case has the sharper bound without the extra exp (w/2). -/
theorem local_quotient_upper :
    ∃ K : ℝ,0≤K ∧ ∀ X : ℝ,admissibleX X →
      let T := log X
      let w := T-log (firstScale X)
      localQuotient 1 X≤K*w*exp (Zeta23.OPICATerminal.displacement*T) ∧
      ∀ j : ℕ,2≤j →
        localQuotient j X≤K*exp (Zeta23.OPICATerminal.displacement*T)*
          exp (w/2)*w^j/((j-1).factorial:ℝ) := by
  obtain ⟨K,hK,henv⟩ := normalized_literal_envelope
  refine ⟨K,hK,fun X hX=>?_⟩
  let T := log X
  let U := log (firstScale X)
  let w := T-U
  let a := Zeta23.OPICATerminal.displacement
  have ha : 0≤a := Zeta23.OPICATerminal.displacement_nonneg
  have hU : log 2≤U := Real.log_le_log (by norm_num) hX.2
  have hw : 0≤w := sub_nonneg.mpr (log_first_scale_le X hX)
  change localQuotient 1 X≤K*w*exp (a*T) ∧ ∀ j : ℕ,2≤j →
    localQuotient j X≤K*exp (a*T)*exp (w/2)*w^j/((j-1).factorial:ℝ)
  constructor
  · obtain ⟨B,hB,hid⟩ := first_local_ramp_background X hX
    have hh := local_quotient_of_uniform_residual 1 X (K*exp (a*T)) le_rfl hX B hB
      (fun t ht=>by
        rw [hid t ht]
        exact (henv t (hU.trans ht.1)).trans
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ht.2 ha)) hK))
    convert hh using 1 <;> ring
  · intro j hj
    have hj1 : 1≤j := by omega
    obtain ⟨B,hB,hbound⟩ := local_residual_volterra_bound K hK henv X hX j hj1
    have hh := local_quotient_of_uniform_residual j X
      (K*exp (a*T)*exp (w/2)*w^(j-1)/((j-1).factorial:ℝ)) hj1 hX B hB
      (fun t ht=>by
        have htu : 0≤t-U := sub_nonneg.mpr ht.1
        have htw : t-U≤w := sub_le_sub_right ht.2 U
        have hexp := exp_le_exp.mpr (show (t-U)/2≤w/2 by linarith)
        have hp := pow_le_pow_left₀ htu htw (j-1)
        refine (hbound t ht).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hp
          (pow_nonneg htu _) (by positivity))
    calc
      _ ≤ w*(K*exp (a*T)*exp (w/2)*w^(j-1)/((j-1).factorial:ℝ)) := hh
      _ = K*exp (a*T)*exp (w/2)*(w^(j-1)*w)/((j-1).factorial:ℝ) := by ring
      _ = _ := by rw [←pow_succ,Nat.sub_add_cancel hj1]

/-- The uniform lower observation uses every legal background and the
infimum, without assuming existence of a minimizing background. -/
theorem local_quotient_native_observation (j : ℕ) (hj : 1≤j) :
    ∃ M : ℝ,0<M ∧ ∀ X t : ℝ,admissibleX X →
      log (firstScale X)≤t-UniversalSinc.fixedScale →
      t+UniversalSinc.fixedScale≤log X →
      |primeFieldFamily 0 t|≤M*localQuotient j X := by
  obtain ⟨m,hm,hmJ⟩ := source_family_uniform_abs_bound j
  let M := max m 1
  have hM : 0<M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨M,hM,fun X t hX hleft hright=>?_⟩
  let U := log (firstScale X)
  let T := log X
  let s := UniversalSinc.fixedScale
  have hcost := local_quotient_cost_finite j X hj ((exp_pos _).trans_le hX.1)
  have hB (B : ℝ→ℝ) (hb : background j B) :
      |primeFieldFamily 0 t|≤M*∫ u in Icc U T,|localRamp j X u-B u| := by
    rw [local_field_conv_eq_native j X t hj hX hleft hright B hb]
    apply convolution_abs_le_window (sourceOrderFamily j)
      (fun u=>localRamp j X u-B u) s U T t M hM.le
      (fun v=>(hmJ v).trans (le_max_left _ _)) (sourceFamily_supported j) (hcost.1 B hb)
    intro v hv
    exact ⟨by linarith [hv.2],by linarith [hv.1]⟩
  by_contra! hbad
  let ε := (|primeFieldFamily 0 t|-M*localQuotient j X)/(2*M)
  have hε : 0<ε := div_pos (sub_pos.mpr hbad) (by positivity)
  obtain ⟨B,hB',hnear⟩ := hcost.2.2.2 ε hε
  have hlt := mul_lt_mul_of_pos_left hnear hM
  have he : M*ε=(|primeFieldFamily 0 t|-M*localQuotient j X)/2 := by
    dsimp [ε]
    field_simp [hM.ne'] <;> ring
  have hobs := hB B hB'
  nlinarith only [hobs,hlt,he,hbad]

/-- A fixed power of the logarithmic horizon is subexponential in T. -/
theorem log_rate_polynomial_zero (C : ℝ) (n : ℕ) (hC : 0≤C) :
    Tendsto (fun T : ℝ=>log (1+C*T^n)/T) atTop (𝓝 0) := by
  have hu : Tendsto (fun T : ℝ=>log (1+C)/T+(n:ℝ)*(log T/T))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x:=log (1+C))).div_atTop
      (tendsto_id : Tendsto (fun T : ℝ=>T) atTop atTop)
    have h2 := (tendsto_const_nhds (x:=(n:ℝ))).mul log_div_self_atTop_zero
    simpa using h1.add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) hu
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have hT0 : 0 ≤ T := by linarith
    exact div_nonneg (log_nonneg (by linarith [mul_nonneg hC (pow_nonneg hT0 n)])) hT0
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have hT0 : 0<T := by linarith
    have hp : 1≤T^n := one_le_pow₀ hT
    have hb : 1+C*T^n≤(1+C)*T^n := by linarith
    have hl := Real.log_le_log (by positivity : 0<1+C*T^n) hb
    rw [Real.log_mul (by positivity : (1+C)≠0) (pow_ne_zero _ hT0.ne'),
      Real.log_pow] at hl
    simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right hl hT0.le

private theorem local_width_identity (T : ℝ) (hT : 0<T) :
    log (firstScale (exp T))=T-2*log T := by
  unfold firstScale
  rw [Real.log_exp,Real.log_div (Real.exp_ne_zero _) (pow_ne_zero _ hT.ne'),
    Real.log_exp,Real.log_pow]
  norm_num

/-- S5.04c: both directions of the exact fixed-order local quotient rate,
with a padded observation of the original native field and the actual
Volterra envelope. The inherited native rate is a named dependency. -/
theorem local_quotient_exact_rate (j : ℕ) (hj : 1≤j) :
    Tendsto (fun X : ℝ=>log (1+localQuotient j X)/log X) atTop
      (𝓝 Zeta23.OPICATerminal.displacement) := by
  let a := Zeta23.OPICATerminal.displacement
  let s := UniversalSinc.fixedScale
  let C' : ℝ := 3/2
  have hs : 0 ≤ s := by norm_num [s,UniversalSinc.fixedScale]
  have ha : 0≤a := Zeta23.OPICATerminal.displacement_nonneg
  obtain ⟨K,hK,hupper⟩ := local_quotient_upper
  obtain ⟨M,hM,hobs⟩ := local_quotient_native_observation j hj
  let A (T : ℝ) := localQuotient j (exp T)
  let E (T : ℝ) := nativeWindowEnergy 0 C' (T-s)
  let L (T : ℝ) := M^2*C'*log (T-s)
  let U (T : ℝ) := (K*(2:ℝ)^j)*T^(j+1)
  have hgeom := inner_log_window_support 2 C' (by norm_num [C']) (by norm_num [C'])
  have hgeom' : ∀ᶠ T : ℝ in atTop,0<T-s ∧
      ∀ t∈Icc (T-s-C'*log (T-s)) (T-s),∀ v∈Icc (-s) s,
        t+v∈Icc (T-2*log T) T := by
    simpa only [s,UniversalSinc.fixedScale] using hgeom.1
  have hratio : Tendsto (fun T : ℝ=>(T-s)/T) atTop (𝓝 1) := by
    simpa only [s,UniversalSinc.fixedScale] using hgeom.2
  have hshift : Tendsto (fun T : ℝ=>T-s) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+s)] with T hT
    linarith
  have hE0 : Tendsto (fun T : ℝ=>log (1+E T)/(2*(T-s))) atTop (𝓝 a) := by
    simpa [E,nativeWindowEnergy,a,native_displacement_eq_terminal,Function.comp_def] using
      (native_fixed_source_window_rate 0 C' (by norm_num [C'])).comp hshift
  have hE : Tendsto (fun T : ℝ=>log (1+E T)/(2*T)) atTop (𝓝 a) := by
    have hprod := hE0.mul hratio
    apply (show Tendsto (fun T=>log (1+E T)/(2*(T-s))*((T-s)/T))
      atTop (𝓝 a) by simpa using hprod).congr'
    filter_upwards [eventually_ge_atTop (1+s)] with T ht
    field_simp [show T≠0 by linarith,show T-s≠0 by linarith]
  have hL : Tendsto (fun T=>log (1+L T)/T) atTop (𝓝 0) := by
    apply log_rate_linear_majorant L (M^2*C') (by positivity)
    filter_upwards [eventually_ge_atTop (1+s)] with T ht
    have hS : 1≤T-s := by linarith
    exact ⟨mul_nonneg (by positivity) (log_nonneg hS),
      mul_le_mul_of_nonneg_left
        ((Real.log_le_self (by linarith : 0≤T-s)).trans (by linarith)) (by positivity)⟩
  have hU : Tendsto (fun T=>log (1+U T)/T) atTop (𝓝 0) :=
    log_rate_polynomial_zero (K*(2:ℝ)^j) (j+1) (by positivity)
  have hadm : ∀ᶠ T : ℝ in atTop,admissibleX (exp T) :=
    Real.tendsto_exp_atTop.eventually eventually_admissible_X
  have hmain : Tendsto (fun T=>log (1+A T)/T) atTop (𝓝 a) := by
    apply log_rate_of_norm_first_observation A E L U a ha _ hL hU hE
    filter_upwards [hgeom',hadm,eventually_ge_atTop (max 4 (1+s))] with T hg hx ht
    have hT4 : 4≤T := (le_max_left _ _).trans ht
    have hT0 : 0<T := by linarith
    have hS1 : 1≤T-s := by linarith [(le_max_right (4:ℝ) (1+s)).trans ht]
    have hT1 : 1≤T := by linarith
    have hA0 : 0≤A T := (quotient_l1_nonneg_and_approx j (exp T) _).1
    have hLi : 0≤L T := mul_nonneg (by positivity) (log_nonneg hS1)
    have hUi : 0≤U T := by positivity
    refine ⟨hA0,nativeWindowEnergy_nonneg _ _ _,hLi,hUi,?_,?_⟩
    · have hJ (t : ℝ) (ht' : t∈Icc (T-s-C'*log (T-s)) (T-s)) :
          |primeFieldFamily 0 t|≤M*A T := by
        apply hobs (exp T) t hx
        · rw [local_width_identity T hT0]
          have h := (hg.2 t ht' (-s) ⟨le_rfl,by linarith⟩).1
          linarith
        · rw [Real.log_exp]
          exact (hg.2 t ht' s ⟨by linarith,le_rfl⟩).2
      have hI : T-s-C'*log (T-s)≤T-s :=
        sub_le_self _ (mul_nonneg (by norm_num [C']) (log_nonneg hS1))
      change (∫ t in Icc (T-s-C'*log (T-s)) (T-s),|primeFieldFamily 0 t|^2)
        ≤ L T*(A T)^2
      calc
        _ ≤ ∫ t in Icc (T-s-C'*log (T-s)) (T-s),(M*A T)^2 := by
          apply setIntegral_mono_on (nativeWindowEnergy_integrable 0 C' (T-s))
            (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
          exact fun t ht'=>pow_le_pow_left₀ (abs_nonneg _) (hJ t ht') 2
        _ = _ := by
          rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hI,
            intervalIntegral.integral_const,smul_eq_mul]
          dsimp [L]
          ring
    · have hw0 : 0≤2*log T := mul_nonneg (by norm_num) (Real.log_nonneg hT1)
      have hw : 2*log T≤2*T := by linarith [Real.log_le_self hT0.le]
      have hp := pow_le_pow_left₀ hw0 hw j
      have hEw : exp ((2*log T)/2)=T := by
        rw [show (2*log T)/2=log T by ring,Real.exp_log hT0]
      obtain ⟨hfirst,hrest⟩ := hupper (exp T) hx
      simp only [Real.log_exp,local_width_identity T hT0] at hfirst hrest
      have hW : T-(T-2*log T)=2*log T := by ring
      rw [hW] at hfirst hrest
      by_cases hj1 : j=1
      · subst j
        have hh : K*(2*log T)*exp (a*T)≤exp (a*T)*(K*2*T^2) := by
          have hsq : T≤T^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT1) hT0.le]
          have hwidth : 2 * log T ≤ 2 * T ^ 2 :=
            hw.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
          calc
            _ ≤ (K * (2 * T ^ 2)) * exp (a*T) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth hK) (exp_nonneg _)
            _ = _ := by ring
        simpa [A,U] using hfirst.trans hh
      · have hj2 : 2≤j := by omega
        have hh := hrest j hj2
        rw [hEw] at hh
        have hfac : (1:ℝ)≤((j-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j-1)
        calc
          _ ≤ K*exp (a*T)*T*(2*log T)^j/((j-1).factorial:ℝ) := hh
          _ ≤ K*exp (a*T)*T*(2*log T)^j := div_le_self (by positivity) hfac
          _ ≤ K*exp (a*T)*T*(2*T)^j := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = exp (a*T)*U T := by dsimp [U]; rw [mul_pow,pow_succ]; ring
  have hcomp := hmain.comp Real.tendsto_log_atTop
  apply hcomp.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  simp [Function.comp_def,A,Real.exp_log hx]

end Zeta23.Step4Compression.Native.S5
