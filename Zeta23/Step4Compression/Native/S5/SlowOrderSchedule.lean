import Zeta23.Step4Compression.Native.S5.SlowOrderDefinitions
import Zeta23.Step4Compression.Native.S5.LongRateComplete

noncomputable section
open Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Zeta23.CCM Zeta23.OPICAFollowup Zeta23.OPICARound6.PrimeDeficit
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

/-- The selected norm is supplied from the compact source only. -/
private theorem slow_observation_of_norm (j : ℕ) (hj : 1≤j)
    (M : ℝ) (hM : 0<M) (hMJ : ∀ t,|sourceOrderFamily j t|≤M)
    (X t : ℝ) (hX : admissibleX X)
    (hleft : log (firstScale X)≤t-UniversalSinc.fixedScale)
    (hright : t+UniversalSinc.fixedScale≤log X) :
    |primeFieldFamily 0 t|≤M*localQuotient j X := by
  let U := log (firstScale X)
  let T := log X
  let s := UniversalSinc.fixedScale
  have hcost := local_quotient_cost_finite j X hj ((exp_pos _).trans_le hX.1)
  have hB (B : ℝ→ℝ) (hb : background j B) :
      |primeFieldFamily 0 t|≤M*∫ u in Icc U T,|localRamp j X u-B u| := by
    rw [local_field_conv_eq_native j X t hj hX hleft hright B hb]
    apply convolution_abs_le_window (sourceOrderFamily j)
      (fun u=>localRamp j X u-B u) s U T t M hM.le
      hMJ (sourceFamily_supported j) (hcost.1 B hb)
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


/-- Transport the exact EM constant, instead of reselecting it from a
statement about the arithmetic quotient. -/
private theorem slow_small_bound (j : ℕ) (hj : 1≤j)
    (B : ℝ→ℝ) (C : ℝ) (hB : background j B) (hC : 0≤C)
    (h : ∀ z≥1,|greenSampling j z-B (log z)|≤C*(1+log z)*z^(1/2-2*(j:ℝ)))
    (α X : ℝ) (hα : 0<α) (hα1 : α<1) (hX : admissibleX X) :
    ∃ B' : ℝ→ℝ,background j B' ∧
      ∀ t∈Icc (log (firstScale X)) (log X),
        |localRamp j X t-longMobius j α X t-B' t|≤
          C*(1+log X)*(cutoff α X:ℝ)^(2*j)*firstScale X^(1/2-2*(j:ℝ)) := by
  let A := firstScale X
  let M := cutoff α X
  let T := log X
  let r : ℝ := 1/2-2*(j:ℝ)
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  have hr : r≤0 := by dsimp [r]; linarith
  have hA0 : 0<A := by dsimp [A]; linarith [hX.2]
  have hA1 : 1≤A := by dsimp [A]; linarith [hX.2]
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hT : 4≤T := by simpa [T] using Real.log_le_log (exp_pos (4:ℝ)) hX.1
  have hM : (M:ℝ)≤A := calc
    _ ≤ A^(1-α) := Nat.floor_le (by positivity)
    _ ≤ A^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
    _ = _ := Real.rpow_one _
  obtain ⟨B₀,hB₀,hEarlier⟩ := small_earlier_background j α X hj
  let w (m : ℕ) : ℝ := (ArithmeticFunction.moebius m:ℝ)/sqrt (m:ℝ)
  let B₁ (t : ℝ) := ∑ m ∈ Finset.Icc 1 M,w m*B (t-log m)
  have hB₁ : background j B₁ := background_finset_sum j _ _
    (fun m _=>background_shift_scale j B (w m) (log m) hB)
  refine ⟨fun t=>B₁ t-B₀ t,background_sub hB₁ hB₀,?_⟩
  intro t ht
  have hAt : A≤exp t := by
    rw [←Real.exp_log hA0]
    exact exp_le_exp.mpr ht.1
  have heq : localRamp j X t-longMobius j α X t-(B₁ t-B₀ t)=
      ∑ m ∈ Finset.Icc 1 M,w m*(greenSampling j (exp t/m)-B (t-log m)) := by
    rw [small_divisor_exact_split j α X t hα hα1 hX ht,
      hEarlier t ht.1 hA0]
    unfold smallFull B₁
    rw [show (∑ m ∈ Finset.Icc 1 M,w m*(greenSampling j (exp t/m)-B (t-log m)))=
      (∑ m ∈ Finset.Icc 1 M,w m*greenSampling j (exp t/m))-
        ∑ m ∈ Finset.Icc 1 M,w m*B (t-log m) by
          simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]]
    change _ = _
    ring
  rw [heq]
  have hpoint (m : ℕ) (hm : m∈Finset.Icc 1 M) :
      |w m*(greenSampling j (exp t/m)-B (t-log m))|≤
        C*(1+T)*A^r*(m:ℝ)^(2*j-1) := by
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hm' : 0<(m:ℝ) := by exact_mod_cast hm0
    have hm1 : 1≤(m:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hmM : (m:ℝ)≤M := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    have hmA := hmM.trans hM
    let z := exp t/m
    have hz : 1≤z := (le_div_iff₀ hm').mpr (by simpa using hmA.trans hAt)
    have hzlog : log z=t-log m := by
      dsimp [z]
      rw [Real.log_div (exp_ne_zero _) hm'.ne',Real.log_exp]
    have hlog : log z≤T := by rw [hzlog]; linarith [Real.log_nonneg hm1,ht.2]
    have hμ : |(ArithmeticFunction.moebius m:ℝ)|≤1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m))
    have hE := h z hz
    rw [hzlog] at hE
    have hpow : z^r/sqrt (m:ℝ)=(exp t)^r*(m:ℝ)^(2*j-1) := by
      have hExp : -(r+1/2)=(↑(2*j-1):ℝ) := by
        dsimp [r]
        push_cast [Nat.cast_sub (show 1≤2*j by omega)]
        ring
      dsimp [z]
      rw [Real.div_rpow (exp_nonneg _) hm'.le,Real.sqrt_eq_rpow]
      calc
        _ = (exp t)^r/((m:ℝ)^r*(m:ℝ)^(1/2:ℝ)) := by ring
        _ = _ := by
          rw [←Real.rpow_add hm',div_eq_mul_inv,←Real.rpow_neg hm'.le,hExp,Real.rpow_natCast]
    have hprice : (exp t)^r≤A^r := Real.rpow_le_rpow_of_nonpos hA0 hAt hr
    rw [abs_mul]
    unfold w
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    calc
      _ ≤ (1/sqrt (m:ℝ))*(C*(1+log z)*z^r) := by
        apply mul_le_mul (div_le_div_of_nonneg_right hμ (sqrt_nonneg _))
          _ (abs_nonneg _) (by positivity)
        simpa [hzlog, z, r] using hE
      _ ≤ (1/sqrt (m:ℝ))*(C*(1+T)*z^r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith) hC) (Real.rpow_nonneg (by positivity : 0≤z) _)
      _ = C*(1+T)*(z^r/sqrt (m:ℝ)) := by ring
      _ = C*(1+T)*((exp t)^r*(m:ℝ)^(2*j-1)) := by rw [hpow]
      _ ≤ _ := by
        calc
          _ ≤ C*(1+T)*(A^r*(m:ℝ)^(2*j-1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hprice (by positivity)) (by positivity)
          _ = _ := by ring
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 M,|w m*(greenSampling j (exp t/m)-B (t-log m))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M,C*(1+T)*A^r*(m:ℝ)^(2*j-1) :=
      Finset.sum_le_sum hpoint
    _ ≤ ∑ m ∈ Finset.Icc 1 M,C*(1+T)*A^r*(M:ℝ)^(2*j-1) := by
      apply Finset.sum_le_sum
      intro m hm
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hm).2) _
    _ = C*(1+T)*(M:ℝ)^(2*j)*A^r := by
      have hc : (Finset.Icc 1 M).card=M := by rw [Nat.card_Icc]; omega
      rw [Finset.sum_const,hc,nsmul_eq_mul]
      have hp : (M:ℝ)^(2*j-1)*(M:ℝ)=(M:ℝ)^(2*j) := by
        rw [←pow_succ,Nat.sub_add_cancel (show 1≤2*j by omega)]
      calc
        _ = C*(1+T)*((M:ℝ)^(2*j-1)*(M:ℝ))*A^r := by ring
        _ = _ := by rw [hp]


private theorem slow_typeI_error (j : ℕ) (α C : ℝ) (hj : 1≤j)
    (hα : 0<α) (hα1 : α<1) (hC : 0≤C)
    (h : ∀ (α X : ℝ),0<α→α<1→admissibleX X→
      ∃ B : ℝ→ℝ,background j B ∧
        ∀ t∈Icc (log (firstScale X)) (log X),
          |localRamp j X t-longMobius j α X t-B t|≤
            C*(1+log X)*(cutoff α X:ℝ)^(2*j)*firstScale X^(1/2-2*(j:ℝ)))
    (X : ℝ) (hX : admissibleX X) :
    0≤typeIErrorPrice j α C X ∧
      |localQuotient j X-longQuotient j α X|≤typeIErrorPrice j α C X := by
  let U := log (firstScale X)
  let T := log X
  let w := T-U
  let A := firstScale X
  have hX0 : 0<X := (exp_pos _).trans_le hX.1
  have hT : 4≤T := by simpa [T] using Real.log_le_log (exp_pos (4:ℝ)) hX.1
  have hUT : U≤T := log_first_scale_le X hX
  have hw : 0≤w := sub_nonneg.mpr hUT
  have hA : 0<A := by dsimp [A]; linarith [hX.2]
  obtain ⟨B,hB,hb⟩ := h α X hα hα1 hX
  let e (t : ℝ) := localRamp j X t-longMobius j α X t-B t
  let I := Icc U T
  have hf : ContinuousOn (localRamp j X) I :=
    (local_ramp_continuous_on j X hj hX0).mono (fun t ht=>ht.2)
  have hg : ContinuousOn (longMobius j α X) I :=
    (long_mobius_continuous_on j α X hj hX0).mono (fun t ht=>ht.2)
  have he : ContinuousOn e I := (hf.sub hg).sub (background_continuous hB).continuousOn
  have hi := quotient_l1_lipschitz_mod_background j X (localRamp j X)
    (longMobius j α X) B e (hf.integrableOn_compact isCompact_Icc)
    (hg.integrableOn_compact isCompact_Icc) (he.integrableOn_compact isCompact_Icc)
    hB (fun t=>by dsimp [e]; ring)
  let D := C*(1+T)*A^(1/2-2*(j:ℝ)*α)
  have hprice := small_divisor_power_price j α X hj hα hα1 hX
  have hpoint : ∀ t∈I,|e t|≤D := by
    intro t ht
    calc
      _ ≤ C*(1+T)*(cutoff α X:ℝ)^(2*j)*A^(1/2-2*(j:ℝ)) := hb t ht
      _ = C*(1+T)*((cutoff α X:ℝ)^(2*j)*A^(1/2-2*(j:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprice (by positivity)
  have hnon : 0≤typeIErrorPrice j α C X := by
    change 0≤C*(1+T)*w*A^(1/2-2*(j:ℝ)*α)
    positivity
  refine ⟨hnon,?_⟩
  calc
    _ ≤ ∫ t in I,|e t| := hi
    _ ≤ ∫ t in I,D :=
      setIntegral_mono_on (he.abs.integrableOn_compact isCompact_Icc)
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc hpoint
    _ = w*D := by
      change (∫ t in Icc U T, D) = w * D
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hUT,
        intervalIntegral.integral_const,smul_eq_mul]
    _ = _ := by dsimp [D,typeIErrorPrice,w,U,T,A]; ring


private theorem local_width_identity (T : ℝ) (hT : 0<T) :
    log (firstScale (exp T))=T-2*log T := by
  unfold firstScale
  rw [Real.log_exp,Real.log_div (Real.exp_ne_zero _) (pow_ne_zero _ hT.ne'),
    Real.log_exp,Real.log_pow]
  norm_num


private theorem slow_price_nonneg (M C : ℕ→ℝ) (j : ℕ) (T : ℝ)
    (hC : 0≤C j) (hT : 1≤T) : 0 ≤ sourceSlowPrice M C j T := by
  unfold sourceSlowPrice
  positivity

private theorem fixed_slow_price_rate (M C : ℕ→ℝ) (j : ℕ)
    (hC : 0≤C j) :
    Tendsto (fun T=>log (1+sourceSlowPrice M C j T)/T) atTop (𝓝 0) := by
  let K := (M j)^2*(3/2)+(2:ℝ)^j+4*C j
  have hK : 0≤K := by dsimp [K]; positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) (log_rate_polynomial_zero K (j+2) hK)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    exact div_nonneg (log_nonneg (by linarith [slow_price_nonneg M C j T hC ht]))
      (by linarith)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    have h₁ : T≤T^(j+2) := by
      simpa only [pow_one] using (pow_le_pow_right₀ ht (show 1≤j+2 by omega))
    have h₂ : T^(j+1)≤T^(j+2) := pow_le_pow_right₀ ht (by omega)
    have h₃ : T^2≤T^(j+2) := pow_le_pow_right₀ ht (by omega)
    have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁
      (by positivity : 0≤(M j)^2*(3/2))) (mul_le_mul_of_nonneg_left h₂
      (by positivity : 0≤(2:ℝ)^j))) (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0≤4*C j))
    have hp : sourceSlowPrice M C j T≤K*T^(j+2) := by
      dsimp [sourceSlowPrice,K]
      linarith only [h]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith [slow_price_nonneg M C j T hC ht])
        (by linarith)) (by linarith)

private theorem eventually_order_paid (M C : ℕ→ℝ) (j : ℕ)
    (hj : 1≤j) (hC : 0≤C j) :
    ∀ᶠ T in atTop,sourceOrderPaid M C j T := by
  have hj0 : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((fixed_slow_price_rate M C j hC).eventually
      (Iio_mem_nhds (one_div_pos.mpr hj0)))
  filter_upwards [eventually_ge_atTop (max 1 B)] with T hT
  exact ⟨hj,fun t ht=>⟨(le_max_left _ _).trans (hT.trans ht),
    (hB t ((le_max_right _ _).trans (hT.trans ht))).le⟩⟩

private theorem slow_order_tends (M C : ℕ→ℝ) (hC : ∀ j≥1,0≤C j) :
    Tendsto (sourceSlowOrder M C) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro j
  let k := max 1 j
  have hk : 1≤k := le_max_left _ _
  filter_upwards [eventually_order_paid M C k hk (hC k hk),
    eventually_ge_atTop (k:ℝ)] with T hpaid ht
  have hfloor : k≤Nat.floor T := (Nat.le_floor_iff' (by omega)).2 ht
  unfold sourceSlowOrder
  exact (le_max_right 1 j).trans
    ((Nat.le_findGreatest hfloor hpaid).trans (le_max_right _ _))

private theorem slow_order_eventually_paid (M C : ℕ→ℝ) (hC : 0≤C 1) :
    ∀ᶠ T in atTop,sourceOrderPaid M C (sourceSlowOrder M C T) T := by
  classical
  filter_upwards [eventually_order_paid M C 1 le_rfl hC,eventually_ge_atTop (1:ℝ)] with T hp ht
  have hf : 1≤Nat.floor T := (Nat.le_floor_iff' (by decide : (1:ℕ)≠0)).2 (by simpa using ht)
  let n := Nat.findGreatest (fun j=>sourceOrderPaid M C j T) (Nat.floor T)
  have hn : 1≤n := Nat.le_findGreatest hf hp
  have he : sourceSlowOrder M C T=n := by unfold sourceSlowOrder; exact max_eq_right hn
  rw [he]
  exact Nat.findGreatest_spec (P := fun k => sourceOrderPaid M C k T) hf hp

private theorem slow_order_ge_one (M C : ℕ→ℝ) (T : ℝ) :
    1 ≤ sourceSlowOrder M C T := by unfold sourceSlowOrder; exact le_max_left _ _

private theorem slow_price_rate (M C : ℕ→ℝ) (hC : ∀ j≥1,0≤C j) :
    Tendsto (fun T=>log (1+sourceSlowPrice M C (sourceSlowOrder M C T) T)/T)
      atTop (𝓝 0) := by
  have hj := slow_order_tends M C hC
  have hcast : Tendsto (fun T=>(sourceSlowOrder M C T:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hj
  have hzero : Tendsto (fun T=>1/(sourceSlowOrder M C T:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) hzero
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    have hj1 := slow_order_ge_one M C T
    exact div_nonneg (log_nonneg
      (by linarith [slow_price_nonneg M C _ T (hC _ hj1) ht])) (by linarith)
  · filter_upwards [slow_order_eventually_paid M C (hC 1 le_rfl)] with T hp
    exact (hp.2 T le_rfl).2

private theorem constant_price_rate (P : ℝ→ℝ) (K : ℝ) (hK : 1≤K)
    (hP : ∀ᶠ T in atTop,0≤P T)
    (h : Tendsto (fun T=>log (1+P T)/T) atTop (𝓝 0)) :
    Tendsto (fun T=>log (1+K*P T)/T) atTop (𝓝 0) := by
  have hc : Tendsto (fun T : ℝ=>log K/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) (by simpa using hc.add h)
  · filter_upwards [hP,eventually_gt_atTop (0:ℝ)] with T hp ht
    exact div_nonneg (log_nonneg (by nlinarith [mul_nonneg (by linarith : 0≤K) hp])) ht.le
  · filter_upwards [hP,eventually_gt_atTop (0:ℝ)] with T hp ht
    have hb : 1+K*P T≤K*(1+P T) := by linarith
    have hl := Real.log_le_log (by nlinarith [mul_nonneg (by linarith : 0≤K) hp]) hb
    rw [Real.log_mul (by linarith : K≠0) (by linarith : 1+P T≠0)] at hl
    simpa only [add_div] using div_le_div_of_nonneg_right hl ht.le

/-- A schedule chosen by the compact norm and EM constants. The fixed
displacement-envelope constant is not used in the order selection. -/
theorem exists_source_only_slow_order :
  ∃ (M C : ℕ→ℝ),
    (∀ j,1≤j→0<M j ∧ (∀ t,|sourceOrderFamily j t|≤M j) ∧
      0≤C j ∧ ∃ B : ℝ→ℝ,background j B ∧
        ∀ z≥1,|greenSampling j z-B (log z)|≤C j*(1+log z)*z^(1/2-2*(j:ℝ))) ∧
    Tendsto (sourceSlowOrder M C) atTop atTop ∧
    (∀ᶠ T in atTop,sourceOrderPaid M C (sourceSlowOrder M C T) T) ∧
    Tendsto (fun T=>log (1+longStandard (sourceSlowOrder M C T) (exp T))/T)
      atTop (𝓝 Zeta23.OPICATerminal.displacement) := by
  classical
  choose m hm hmJ using source_family_uniform_abs_bound
  have hEM : ∀ n : ℕ,GreenSamplingEM (n+1) :=
    fun n=>green_sampling_em_predicate (n+1) (by omega)
  unfold GreenSamplingEM at hEM
  choose B c hB hc hEM using hEM
  let M (j : ℕ) := max 1 (m j)
  let C (j : ℕ) := c (j-1)
  have hM (j : ℕ) : 0<M j := zero_lt_one.trans_le (le_max_left _ _)
  have hMJ (j : ℕ) : ∀ t,|sourceOrderFamily j t|≤M j :=
    fun t=>(hmJ j t).trans (le_max_right _ _)
  have hC (j : ℕ) : 0≤C j := hc (j-1)
  have hBg (j : ℕ) (hj : 1≤j) :
      ∃ F : ℝ→ℝ,background j F ∧ ∀ z≥1,
        |greenSampling j z-F (log z)|≤C j*(1+log z)*z^(1/2-2*(j:ℝ)) := by
    refine ⟨B (j-1),?_,?_⟩
    · simpa only [Nat.sub_add_cancel hj] using hB (j-1)
    · simpa only [C,Nat.sub_add_cancel hj] using hEM (j-1)
  let J := sourceSlowOrder M C
  have hjT : Tendsto J atTop atTop := slow_order_tends M C (fun j _=>hC j)
  have hj1 (T : ℝ) : 1≤J T := slow_order_ge_one M C T
  have hpaid := slow_order_eventually_paid M C (hC 1)
  refine ⟨M,C,fun j hj=>⟨hM j,hMJ j,hC j,hBg j hj⟩,hjT,hpaid,?_⟩
  let a := Zeta23.OPICATerminal.displacement
  let s := UniversalSinc.fixedScale
  let C' : ℝ := 3/2
  have hs : 0 ≤ s := by norm_num [s,UniversalSinc.fixedScale]
  have ha := Zeta23.OPICATerminal.displacement_nonneg
  obtain ⟨K,hK,hupper⟩ := local_quotient_upper
  let P (T : ℝ) := sourceSlowPrice M C (J T) T
  let A (T : ℝ) := localQuotient (J T) (exp T)
  let E (T : ℝ) := nativeWindowEnergy 0 C' (T-s)
  let L (T : ℝ) := longStandard (J T) (exp T)
  have hP : Tendsto (fun T=>log (1+P T)/T) atTop (𝓝 0) :=
    slow_price_rate M C (fun j _=>hC j)
  have hP0 : ∀ᶠ T in atTop,0≤P T := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    exact slow_price_nonneg M C _ T (hC _) ht
  have hKP := constant_price_rate P (max 1 K) (le_max_left _ _) hP0 hP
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
  have hadm : ∀ᶠ T : ℝ in atTop,admissibleX (exp T) :=
    Real.tendsto_exp_atTop.eventually eventually_admissible_X
  have hA : Tendsto (logRate A) atTop (𝓝 a) := by
    apply log_rate_of_norm_first_observation A E P (fun T=>max 1 K*P T) a ha _ hP hKP hE
    filter_upwards [hgeom',hadm,hP0,eventually_ge_atTop (max 4 (1+s))] with T hg hx hp ht
    let j := J T
    have hj : 1≤j := hj1 T
    have hT4 : 4≤T := (le_max_left _ _).trans ht
    have hT0 : 0<T := by linarith
    have hS1 : 1≤T-s := by linarith [(le_max_right (4:ℝ) (1+s)).trans ht]
    have hT1 : 1≤T := by linarith
    have hA0 : 0≤A T := (quotient_l1_nonneg_and_approx j (exp T) _).1
    refine ⟨hA0,nativeWindowEnergy_nonneg _ _ _,hp,mul_nonneg (by positivity) hp,?_,?_⟩
    · have hJ (t : ℝ) (ht' : t∈Icc (T-s-C'*log (T-s)) (T-s)) :
          |primeFieldFamily 0 t|≤M j*A T := by
        apply slow_observation_of_norm j hj (M j) (hM j) (hMJ j) (exp T) t hx
        · rw [local_width_identity T hT0]
          have h := (hg.2 t ht' (-s) ⟨le_rfl,by linarith⟩).1
          linarith
        · rw [Real.log_exp]
          exact (hg.2 t ht' s ⟨by linarith,le_rfl⟩).2
      have hI : T-s-C'*log (T-s)≤T-s :=
        sub_le_self _ (mul_nonneg (by norm_num [C']) (log_nonneg hS1))
      have hprice : (M j)^2*C'*log (T-s)≤P T := by
        have hlog : log (T-s)≤T :=
          (Real.log_le_self (by linarith : 0≤T-s)).trans (by linarith)
        have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0≤(M j)^2*C')
        dsimp [P,sourceSlowPrice,C',j] at *
        nlinarith only [h,show 0≤(2:ℝ)^(J T)*T^(J T+1) by positivity,
          show 0≤4*C (J T)*T^2 from mul_nonneg (mul_nonneg (by norm_num) (hC _)) (sq_nonneg T)]
      change (∫ t in Icc (T-s-C'*log (T-s)) (T-s),|primeFieldFamily 0 t|^2)
        ≤ P T*(A T)^2
      calc
        _ ≤ ∫ t in Icc (T-s-C'*log (T-s)) (T-s),(M j*A T)^2 := by
          apply setIntegral_mono_on (nativeWindowEnergy_integrable 0 C' (T-s))
            (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
          exact fun t ht'=>pow_le_pow_left₀ (abs_nonneg _) (hJ t ht') 2
        _ = (M j)^2*C'*log (T-s)*(A T)^2 := by
          rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hI,
            intervalIntegral.integral_const,smul_eq_mul]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hprice (sq_nonneg _)
    · have hw0 : 0≤2*log T := mul_nonneg (by norm_num) (Real.log_nonneg hT1)
      have hw : 2*log T≤2*T := by linarith [Real.log_le_self hT0.le]
      have hpw := pow_le_pow_left₀ hw0 hw j
      have hEw : exp ((2*log T)/2)=T := by
        rw [show (2*log T)/2=log T by ring,Real.exp_log hT0]
      obtain ⟨hfirst,hrest⟩ := hupper (exp T) hx
      simp only [Real.log_exp,local_width_identity T hT0] at hfirst hrest
      have hW : T-(T-2*log T)=2*log T := by ring
      rw [hW] at hfirst hrest
      have hup : A T≤exp (a*T)*(K*((2:ℝ)^j*T^(j+1))) := by
        change localQuotient j (exp T)≤_
        by_cases hjone : j=1
        · rw [hjone]
          have hsq : T≤T^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT1) hT0.le]
          have hwidth : 2 * log T ≤ 2 * T ^ 2 :=
            hw.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
          calc
            _ ≤ K*(2*log T)*exp (a*T) := hfirst
            _ ≤ K*(2*T^2)*exp (a*T) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth hK) (exp_nonneg _)
            _ = _ := by norm_num <;> ring
        · have hj2 : 2≤j := by omega
          have hh := hrest j hj2
          rw [hEw] at hh
          have hfac : (1:ℝ)≤((j-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j-1)
          calc
            _ ≤ K*exp (a*T)*T*(2*log T)^j/((j-1).factorial:ℝ) := hh
            _ ≤ K*exp (a*T)*T*(2*log T)^j := div_le_self (by positivity) hfac
            _ ≤ K*exp (a*T)*T*(2*T)^j := mul_le_mul_of_nonneg_left hpw (by positivity)
            _ = _ := by rw [mul_pow,pow_succ]; ring
      have hprice : (2:ℝ)^j*T^(j+1)≤P T := by
        change _ ≤ (M j)^2*(3/2)*T + (2:ℝ)^j*T^(j+1)+4*C j*T^2
        linarith only [show 0≤(M j)^2*(3/2)*T by positivity,
          show 0≤4*C j*T^2 from mul_nonneg (mul_nonneg (by norm_num) (hC j)) (sq_nonneg T)]
      exact hup.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (le_max_right 1 K) hprice (by positivity) (by positivity))
        (exp_nonneg _))
  apply log_rate_stable_subpower_error_limit A L P a _ hA hP
  filter_upwards [hadm,hP0,eventually_ge_atTop (4:ℝ)] with T hx hp ht
  let j := J T
  have hj := hj1 T
  obtain ⟨F,hF,hEM'⟩ := hBg j hj
  have hα := standard_alpha_bounds j hj
  have he := slow_typeI_error j (standardAlpha j) (C j) hj hα.1 hα.2
    (hC j) (slow_small_bound j hj F (C j) hF (hC j) hEM') (exp T) hx
  have he' : typeIErrorPrice j (standardAlpha j) (C j) (exp T)≤P T := by
    unfold typeIErrorPrice
    rw [standard_typeI_exponent_zero j hj,Real.rpow_zero,mul_one,
      Real.log_exp,local_width_identity T (by linarith)]
    have hw : 2*log T≤2*T := by linarith [Real.log_le_self (by linarith : 0≤T)]
    have hw0 : 0≤2*log T := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    have hbd : C j*(1+T)*(2*log T)≤4*C j*T^2 := by
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left
        (show 1+T≤2*T by linarith) (hC j)) hw hw0 (mul_nonneg (hC j) (by linarith))
      nlinarith only [hh]
    have hprice : 4*C j*T^2≤P T := by
      change _ ≤ (M j)^2*(3/2)*T + (2:ℝ)^j*T^(j+1)+4*C j*T^2
      linarith only [show 0≤(M j)^2*(3/2)*T by positivity,
        show 0≤(2:ℝ)^j*T^(j+1) by positivity]
    rw [show T-(T-2*log T)=2*log T by ring]
    exact hbd.trans hprice
  exact ⟨(quotient_l1_nonneg_and_approx j (exp T) _).1,
    (quotient_l1_nonneg_and_approx j (exp T) _).1,hp,he.2.trans he'⟩

/-- Even the explicit upper bound (not just the actual cofactor count)
has zero logarithmic exponent for a qualified diverging order. -/
theorem slow_order_cofactor_subpower (J : ℝ→ℕ)
    (hJ : Tendsto J atTop atTop) :
    Tendsto (fun T=>log (1+(exp T)^(standardAlpha (J T))*
      T^(2*(1-standardAlpha (J T))))/T) atTop (𝓝 0) := by
  have hcast : Tendsto (fun T=>(J T:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hJ
  have hden : Tendsto (fun T=>4*(J T:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hcast
    filter_upwards [] with T
    have hj : 0 ≤ (J T : ℝ) := Nat.cast_nonneg _
    linarith
  have hα : Tendsto (fun T=>standardAlpha (J T)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop hden
  have hpoly := log_rate_polynomial_zero 1 2 zero_le_one
  have hu : Tendsto (fun T=>standardAlpha (J T)+log (1+T^2)/T) atTop (𝓝 0) := by
    simpa using hα.add hpoly
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) hu
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    have hT : 0 ≤ T := by linarith
    have hp := mul_nonneg (Real.rpow_nonneg (exp_nonneg T) (standardAlpha (J T)))
      (Real.rpow_nonneg hT (2*(1-standardAlpha (J T))))
    exact div_nonneg (log_nonneg (le_add_of_nonneg_right hp)) hT
  · filter_upwards [eventually_ge_atTop (1:ℝ),hJ.eventually (eventually_ge_atTop (1:ℕ))] with T ht hj
    let α := standardAlpha (J T)
    have hα' := standard_alpha_bounds (J T) hj
    have hT : 0<T := by linarith
    have hpow : T^(2*(1-α))≤T^2 := by
      rw [←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith [hα'.1])
    have hexp : (exp T)^α=exp (α*T) := by
      rw [Real.rpow_def_of_pos (exp_pos _),Real.log_exp,mul_comm]
    have h1 : 1≤exp (α*T) := one_le_exp_iff.mpr (mul_nonneg hα'.1.le hT.le)
    have hb : 1+(exp T)^α*T^(2*(1-α))≤exp (α*T)*(1+T^2) := by
      rw [hexp]
      nlinarith only [mul_le_mul_of_nonneg_left hpow (exp_nonneg (α*T)),h1]
    have hl := Real.log_le_log (by positivity : 0<1+(exp T)^α*T^(2*(1-α))) hb
    rw [Real.log_mul (exp_ne_zero _) (by positivity : 1+T^2≠0),Real.log_exp] at hl
    calc
      _ ≤ (α*T+log (1+T^2))/T := div_le_div_of_nonneg_right hl hT.le
      _ = _ := by change _ = α+log (1+T^2)/T; field_simp [hT.ne']

end Zeta23.Step4Compression.Native.S5
