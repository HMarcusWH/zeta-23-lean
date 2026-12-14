import Zeta23.Step4Compression.Native.S5.GreenSamplingEM
import Zeta23.Step4Compression.Native.S5Prefix.PrefixPrice

noncomputable section
open Real Set Filter MeasureTheory Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Topology
open Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

theorem standard_alpha_bounds (j : ℕ) (hj : 1≤j) :
    0<standardAlpha j ∧ standardAlpha j<1 := by
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  unfold standardAlpha
  exact ⟨by positivity,(div_lt_iff₀ (by positivity : 0<4*(j:ℝ))).mpr (by linarith)⟩

theorem standard_typeI_exponent_zero (j : ℕ) (hj : 1≤j) :
    1/2-2*(j:ℝ)*standardAlpha j=0 := by
  have hj0 : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  unfold standardAlpha
  field_simp [hj0.ne'] <;> ring

/-- The actual signed coefficient has modulus at most one; no cancellation
is assumed. The m^(2j-1) weight pays the complete finite small-divisor sum. -/
theorem small_divisor_bound_of_sampling (j : ℕ) (hj : 1≤j)
    (hEM : GreenSamplingEM j) :
    ∃ C : ℝ,0≤C ∧ ∀ (α X : ℝ),0<α→α<1→admissibleX X→
      ∃ B : ℝ→ℝ,background j B ∧
        ∀ t∈Icc (log (firstScale X)) (log X),
          |localRamp j X t-longMobius j α X t-B t|≤
            C*(1+log X)*(cutoff α X:ℝ)^(2*j)*firstScale X^(1/2-2*(j:ℝ)) := by
  obtain ⟨B,C,hB,hC,h⟩ := hEM
  refine ⟨C,hC,fun α X hα hα1 hX=>?_⟩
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

/-- The cutoff floor is paid, including equality at the standard choice. -/
theorem small_divisor_power_price (j : ℕ) (α X : ℝ)
    (hj : 1≤j) (hα : 0<α) (hα1 : α<1) (hX : admissibleX X) :
    (cutoff α X:ℝ)^(2*j)*firstScale X^(1/2-2*(j:ℝ))≤
      firstScale X^(1/2-2*(j:ℝ)*α) := by
  let A := firstScale X
  have hA : 0<A := by dsimp [A]; linarith [hX.2]
  have hf : (cutoff α X:ℝ)≤A^(1-α) := Nat.floor_le (by positivity)
  calc
    _ ≤ (A^(1-α))^(2*j)*A^(1/2-2*(j:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hf _)
        (Real.rpow_nonneg hA.le _)
    _ = A^((1-α)*(2*(j:ℝ)))*A^(1/2-2*(j:ℝ)) := by
      rw [Real.rpow_mul hA.le,show 2*(j:ℝ)=(↑(2*j):ℝ) by push_cast; ring,Real.rpow_natCast]
    _ = _ := by rw [←Real.rpow_add hA]; congr 1 <;> ring

/-- S5.05g: standard cutoff and complete removed history, with a single
background on the entire local interval. -/
theorem small_divisor_removed_background (j : ℕ) (hj : 1≤j) :
    ∃ C : ℝ,0≤C ∧ ∀ X : ℝ,admissibleX X →
      ∃ B : ℝ→ℝ,background j B ∧
        ∀ t∈Icc (log (firstScale X)) (log X),
          |localRamp j X t-longMobius j (standardAlpha j) X t-B t|≤
            C*(1+log X)*(cutoff (standardAlpha j) X:ℝ)^(2*j)*
              firstScale X^(1/2-2*(j:ℝ)) ∧
          C*(1+log X)*(cutoff (standardAlpha j) X:ℝ)^(2*j)*
              firstScale X^(1/2-2*(j:ℝ))≤C*(1+log X) := by
  obtain ⟨C,hC,h⟩ := small_divisor_bound_of_sampling j hj
    (green_sampling_em_predicate j hj)
  have hα := standard_alpha_bounds j hj
  refine ⟨C,hC,fun X hX=>?_⟩
  obtain ⟨B,hB,hb⟩ := h (standardAlpha j) X hα.1 hα.2 hX
  refine ⟨B,hB,fun t ht=>⟨hb t ht,?_⟩⟩
  have hp := small_divisor_power_price j (standardAlpha j) X hj hα.1 hα.2 hX
  rw [standard_typeI_exponent_zero j hj,Real.rpow_zero] at hp
  have hT : 4≤log X := by simpa using Real.log_le_log (exp_pos (4:ℝ)) hX.1
  calc
    _ = C*(1+log X)*((cutoff (standardAlpha j) X:ℝ)^(2*j)*
      firstScale X^(1/2-2*(j:ℝ))) := by ring
    _ ≤ C*(1+log X)*1 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

def typeIErrorPrice (j : ℕ) (α C X : ℝ) : ℝ :=
  C*(1+log X)*(log X-log (firstScale X))*firstScale X^(1/2-2*(j:ℝ)*α)

/-- Quotient transport uses a true finite integrable residual and the
same background, not a minimizer or a cardinality surrogate. -/
theorem typeI_quotient_error (j : ℕ) (α : ℝ) (hj : 1≤j)
    (hα : 0<α) (hα1 : α<1) :
    ∃ C : ℝ,0≤C ∧ ∀ X : ℝ,admissibleX X →
      0≤typeIErrorPrice j α C X ∧
      |localQuotient j X-longQuotient j α X|≤typeIErrorPrice j α C X := by
  obtain ⟨C,hC,h⟩ := small_divisor_bound_of_sampling j hj
    (green_sampling_em_predicate j hj)
  refine ⟨C,hC,fun X hX=>?_⟩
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

theorem typeI_error_rate_upper (j : ℕ) (α C : ℝ) (hC : 0≤C) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      log (1+typeIErrorPrice j α C X)/log X ≤ max 0 (1/2-2*(j:ℝ)*α)+ε := by
  let e := max 0 (1/2-2*(j:ℝ)*α)
  have he : 0≤e := le_max_left _ _
  have hlim : Tendsto (fun X : ℝ=>log (1+4*C*(log X)^2)/log X) atTop (𝓝 0) := by
    apply log_rate_polylog_zero _ (4*C) 2 (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    exact ⟨by positivity,le_rfl⟩
  intro ε hε
  have hsmall_event : ∀ᶠ X : ℝ in atTop, log (1+4*C*(log X)^2)/log X < ε :=
    hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε from hε))
  filter_upwards [eventually_admissible_X,hsmall_event] with X hX hsmall
  let T := log X
  let A := firstScale X
  let w := T-log A
  have hX0 : 0<X := (exp_pos _).trans_le hX.1
  have hT : 4≤T := by simpa [T] using Real.log_le_log (exp_pos (4:ℝ)) hX.1
  have hT0 : 0<T := by linarith
  have hA0 : 0<A := by dsimp [A]; linarith [hX.2]
  have hA1 : 1≤A := by dsimp [A]; linarith [hX.2]
  have hAX : A≤X := by
    dsimp [A,firstScale]
    exact div_le_self hX0.le (by change 1≤T^2; nlinarith)
  have hw : w=2*log T := by
    dsimp [w,A,firstScale,T]
    rw [Real.log_div hX0.ne' (by positivity : (log X)^2≠0),Real.log_pow]
    ring
  have hw0 : 0≤w := sub_nonneg.mpr (log_first_scale_le X hX)
  have hw' : w≤2*T := by rw [hw]; linarith [Real.log_le_self hT0.le]
  have hp : A^(1/2-2*(j:ℝ)*α)≤exp (e*T) := by
    calc
      _ ≤ A^e := Real.rpow_le_rpow_of_exponent_le hA1 (le_max_right _ _)
      _ ≤ X^e := Real.rpow_le_rpow hA0.le hAX he
      _ = _ := by rw [Real.rpow_def_of_pos hX0]; congr 1 <;> ring
  have hE : typeIErrorPrice j α C X≤(4*C*T^2)*exp (e*T) := by
    change C*(1+T)*w*A^(1/2-2*(j:ℝ)*α)≤_
    have h1 : C*(1+T)*w≤4*C*T^2 := by
      calc
        _ ≤ C*(2*T)*(2*T) := mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith) hC) hw' hw0 (by positivity)
        _ = _ := by ring
    exact mul_le_mul h1 hp (Real.rpow_nonneg hA0.le _) (by positivity)
  have hE0 : 0≤typeIErrorPrice j α C X := by
    change 0≤C*(1+T)*w*A^(1/2-2*(j:ℝ)*α)
    positivity
  have hexp : 1≤exp (e*T) := Real.one_le_exp_iff.mpr (by positivity)
  have hlog := Real.log_le_log (by linarith : 0<1+typeIErrorPrice j α C X)
    (show 1+typeIErrorPrice j α C X≤(1+4*C*T^2)*exp (e*T) by
      nlinarith only [hE,hexp])
  rw [Real.log_mul (by positivity : 1+4*C*T^2≠0) (Real.exp_ne_zero _),Real.log_exp] at hlog
  have hsmall' : log (1+4*C*T^2)<ε*T := (div_lt_iff₀ hT0).mp hsmall
  exact (div_le_iff₀ hT0).mpr (by linarith only [hlog,hsmall'])

end Zeta23.Step4Compression.Native.S5
