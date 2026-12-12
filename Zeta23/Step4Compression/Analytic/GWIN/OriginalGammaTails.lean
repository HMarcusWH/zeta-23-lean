import Zeta23.Step4Compression.Analytic.GWIN.GammaWindow
import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
namespace Zeta23.Step4Compression.Analytic.GWIN

private theorem raw_integral (k : ℕ) (r : ℝ) (hr : 0<r) :
    (∫ v : ℝ in Ioi 0,v^k*exp (-r*v))=(k.factorial:ℝ)/r^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k:ℝ)+1) (r := r) (by positivity) hr
  rw [show (k:ℝ)+1-1=(k:ℝ) by ring] at h
  simp only [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have hcast : ((k:ℝ)+1) = ((k+1:ℕ):ℝ) := by simp
  rw [hcast, Real.rpow_natCast, one_div, inv_pow] at h
  rw [div_eq_mul_inv, mul_comm (k.factorial : ℝ)]
  simpa only [neg_mul] using h

private theorem raw_integrable (k : ℕ) (r : ℝ) (hr : 0<r) :
    IntegrableOn (fun v : ℝ=>v^k*exp (-r*v)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [raw_integral k r hr]
  positivity

private theorem log_growth_constant (t : ℝ) (ht : 0≤t) :
    log (exp (2*t)+1)≤2*t+log 2 := by
  have he : 1≤exp (2*t) := Real.one_le_exp_iff.mpr (by linarith)
  have hh := Real.log_le_log (by positivity : 0<exp (2*t)+1)
    (show exp (2*t)+1≤2*exp (2*t) by linarith)
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hh
  exact hh.trans_eq (add_comm _ _)

private theorem lower_scalar_budget (t : ℝ) (ht : 90≤t)
    (ht' : 27*exp 2≤t) :
    let k := Nat.ceil (t^2/9)
    let Z := (k.factorial:ℝ)/3^(k+1)
    (exp (2*t)+1)*t^(k+1)/Z≤exp (-t)/8 := by
  let k := Nat.ceil (t^2/9)
  let Z : ℝ := (k.factorial:ℝ)/3^(k+1)
  have ht0 : 0<t := by linarith
  have hk : t^2/9≤(k:ℝ) := Nat.le_ceil _
  have hk1 : 1≤k := by
    have hh : (1:ℝ)≤k := by nlinarith
    exact_mod_cast hh
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hbound : t*(3*exp 2)≤(k:ℝ) := by
    have hm := mul_le_mul_of_nonneg_right ht' ht0.le
    nlinarith only [hk,hm]
  have hlog := Real.log_le_log (by positivity : 0<t*(3*exp 2)) hbound
  rw [Real.log_mul ht0.ne' (by positivity),Real.log_mul (by norm_num) (Real.exp_ne_zero _),
    Real.log_exp] at hlog
  have hst := Stirling.le_log_factorial_stirling (show k≠0 by omega)
  have hlogk0 : 0≤log (k:ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hlogpi : 0≤log (2*Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hfact : (k:ℝ)*log k-k≤log (k.factorial:ℝ) := by linarith only [hst,hlogk0,hlogpi]
  have hmul := mul_le_mul_of_nonneg_left hlog hk0.le
  have hlogt : log t≤t := by linarith [Real.log_le_sub_one_of_pos ht0]
  have hlog2 : log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog3 : log (3:ℝ)≤2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hlog8 : log (8:ℝ)≤7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have hquad : 4*t+10≤t^2/9 := by nlinarith [mul_nonneg (show 0≤t-90 by linarith) ht0.le]
  have hL : 0<(exp (2*t)+1)*t^(k+1)/Z := by positivity
  have hR : 0<exp (-t)/8 := by positivity
  apply (Real.log_le_log_iff hL hR).mp
  rw [Real.log_div (by positivity) hZ.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp]
  dsimp [Z]
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Nat.cast_succ]
  have hC := log_growth_constant t ht0.le
  nlinarith only [hC,hfact,hmul,hlogt,hlog2,hlog3,hlog8,hquad,hk]

private theorem upper_scalar_budget (t : ℝ) (ht : 90≤t) :
    let k := Nat.ceil (t^2/9)
    (exp (2*t)+1)*exp (-t^2)*3^(k+1)≤exp (-t)/8 := by
  let k := Nat.ceil (t^2/9)
  have ht0 : 0≤t := by linarith
  have hk : (k:ℝ)<t^2/9+1 := Nat.ceil_lt_add_one (by positivity)
  have hlog3 : log (3:ℝ)≤2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hlog2 : log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog8 : log (8:ℝ)≤7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have hm := mul_le_mul_of_nonneg_left hlog3 (show 0≤(k:ℝ)+1 by positivity)
  have hquad : 3*t+12≤(7/9:ℝ)*t^2 := by
    nlinarith [mul_nonneg (show 0≤t-90 by linarith) ht0]
  apply (Real.log_le_log_iff (by positivity : 0<(exp (2*t)+1)*exp (-t^2)*3^(k+1))
    (by positivity : 0<exp (-t)/8)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp,Real.log_pow,
    Nat.cast_succ,Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp]
  have hC := log_growth_constant t ht0
  nlinarith only [hC,hlog2,hlog8,hm,hk,hquad]

private def loss (H : ℝ→ℝ) (t : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  max 0 (exp (-t)-H v)*(v^k*exp (-3*v))

private theorem loss_bound (H : ℝ→ℝ) (t : ℝ) (k : ℕ) (ht : 0≤t)
    (hg : ∀ v≥0,|H v|≤exp (2*t+v)) (v : ℝ) (hv : 0≤v) :
    0≤loss H t k v ∧
    loss H t k v≤(exp (2*t)+1)*(v^k*exp (-2*v)) := by
  have hq : exp (-t)≤exp v := Real.exp_le_exp.mpr (by linarith)
  have hH := (abs_le.mp (hg v hv)).1
  have h1 : exp (-t)-H v≤(exp (2*t)+1)*exp v := by
    rw [add_mul,one_mul,← Real.exp_add]
    linarith only [hq,hH]
  have hmax := max_le (by positivity : 0≤(exp (2*t)+1)*exp v) h1
  refine ⟨by dsimp [loss]; positivity,?_⟩
  have hm := mul_le_mul_of_nonneg_right hmax
    (show 0≤v^k*exp (-3*v) by positivity)
  calc
    _ ≤ _ := hm
    _ = _ := by
      rw [show (exp (2*t)+1)*exp v*(v^k*exp (-3*v))=
        (exp (2*t)+1)*(v^k*(exp v*exp (-3*v))) by ring,
        ← Real.exp_add]
      congr 3
      ring

private theorem loss_integrable (H : ℝ→ℝ) (t : ℝ) (k : ℕ) (ht : 0≤t)
    (hm : Measurable H) (hg : ∀ v≥0,|H v|≤exp (2*t+v)) :
    IntegrableOn (loss H t k) (Ioi 0) := by
  have hdom := (raw_integrable k 2 (by norm_num)).const_mul (exp (2*t)+1)
  apply hdom.mono'
  · have hmeas : Measurable (loss H t k) := by unfold loss; fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hh := loss_bound H t k ht hg v hv.le
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2

/-- Original lower tail: the reviewed factorial majorant, not the
alternative fixed-tilt budget. -/
theorem gamma_lower_tail_subexp :
    ∀ᶠ t : ℝ in atTop,
      let k := Nat.ceil (t^2/9)
      let Z := (k.factorial:ℝ)/3^(k+1)
      (exp (2*t)+1)*t^(k+1)/Z≤exp (-t)/8 ∧
      ∀ H : ℝ→ℝ, Measurable H → (∀ v≥0,|H v|≤exp (2*t+v)) →
        (∫ v in Ioo 0 t,max 0 (exp (-t)-H v)*(v^k*exp (-3*v)))/Z ≤
          (exp (2*t)+1)*t^(k+1)/Z := by
  filter_upwards [eventually_ge_atTop (90:ℝ),eventually_ge_atTop (27*exp 2)] with t ht ht'
  let k := Nat.ceil (t^2/9)
  let Z : ℝ := (k.factorial:ℝ)/3^(k+1)
  have ht0 : 0≤t := by linarith
  have hZ : 0<Z := by dsimp [Z]; positivity
  refine ⟨lower_scalar_budget t ht ht',?_⟩
  intro H hm hg
  have hI : IntegrableOn (loss H t k) (Ioo 0 t) :=
    (loss_integrable H t k ht0 hm hg).mono_set Ioo_subset_Ioi_self
  let C := (exp (2*t)+1)*t^k
  have hC : IntegrableOn (fun _ : ℝ=>C) (Ioo 0 t) := by
    exact continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hM : (∫ v in Ioo 0 t,loss H t k v)≤∫ _ in Ioo 0 t,C := by
    apply setIntegral_mono_on hI hC measurableSet_Ioo
    intro v hv
    have hh := (loss_bound H t k ht0 hg v hv.1.le).2
    have hpow : v^k≤t^k := pow_le_pow_left₀ hv.1.le hv.2.le _
    have he : exp (-2*v)≤1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
    have hvk : 0≤v^k := pow_nonneg hv.1.le _
    have hh' : v^k*exp (-2*v)≤t^k := (mul_le_of_le_one_right hvk he).trans hpow
    exact hh.trans (mul_le_mul_of_nonneg_left hh' (by positivity))
  have hval : (∫ _ in Ioo 0 t,C)= (exp (2*t)+1)*t^(k+1) := by
    simp [C,MeasureTheory.integral_const,ht0,pow_succ,smul_eq_mul]
    ring
  change (∫ v in Ioo 0 t,loss H t k v)/Z≤_
  exact div_le_div_of_nonneg_right (hM.trans_eq hval) hZ.le

/-- Original upper tail: retain the genuine negative contribution and
the normalized rate-three Gamma weight. -/
theorem gamma_upper_tail_subexp :
    ∀ᶠ t : ℝ in atTop,
      let k := Nat.ceil (t^2/9)
      let Z := (k.factorial:ℝ)/3^(k+1)
      (exp (2*t)+1)*exp (-t^2)*3^(k+1)≤exp (-t)/8 ∧
      ∀ H : ℝ→ℝ, Measurable H → (∀ v≥0,|H v|≤exp (2*t+v)) →
        (∫ v in Ioi (t^2),max 0 (exp (-t)-H v)*(v^k*exp (-3*v)))/Z ≤
          (exp (2*t)+1)*exp (-t^2)*3^(k+1) := by
  filter_upwards [eventually_ge_atTop (90:ℝ)] with t ht
  let k := Nat.ceil (t^2/9)
  let Z : ℝ := (k.factorial:ℝ)/3^(k+1)
  let C := (exp (2*t)+1)*exp (-t^2)
  have ht0 : 0≤t := by linarith
  have hZ : 0<Z := by dsimp [Z]; positivity
  refine ⟨upper_scalar_budget t ht,?_⟩
  intro H hm hg
  have hs : Ioi (t^2)⊆Ioi (0:ℝ) := fun v hv=>(sq_nonneg t).trans_lt hv
  have hI : IntegrableOn (loss H t k) (Ioi (t^2)) :=
    (loss_integrable H t k ht0 hm hg).mono_set hs
  have hJ : IntegrableOn (fun v : ℝ=>C*(v^k*exp (-v))) (Ioi 0) := by
    change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
    simpa only [neg_mul, one_mul] using (raw_integrable k 1 (by norm_num)).const_mul C
  have hM : (∫ v in Ioi (t^2),loss H t k v)≤
      ∫ v in Ioi (t^2),C*(v^k*exp (-v)) := by
    apply setIntegral_mono_on hI (hJ.mono_set hs) measurableSet_Ioi
    intro v hv
    have hv0 : 0≤v := (hs hv).le
    have h := (loss_bound H t k ht0 hg v hv0).2
    have he : exp (-2*v)≤exp (-t^2)*exp (-v) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [show t^2 < v from hv])
    have hh := mul_le_mul_of_nonneg_left he
      (show 0≤(exp (2*t)+1)*v^k by positivity)
    dsimp [C]
    nlinarith only [h,hh]
  have hM' : (∫ v in Ioi (t^2),C*(v^k*exp (-v)))≤
      ∫ v in Ioi 0,C*(v^k*exp (-v)) :=
    setIntegral_mono_set hJ
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        exact mul_nonneg (by dsimp [C]; positivity)
          (mul_nonneg (pow_nonneg hv.le _) (Real.exp_pos _).le))
      (Filter.Eventually.of_forall hs)
  have hval : (∫ v in Ioi 0,C*(v^k*exp (-v)))=C*(k.factorial:ℝ) := by
    rw [integral_const_mul]
    have hi := raw_integral k 1 (by norm_num)
    simpa using congrArg (fun x : ℝ=>C*x) hi
  change (∫ v in Ioi (t^2),loss H t k v)/Z≤_
  calc
    _ ≤ C*(k.factorial:ℝ)/Z :=
      div_le_div_of_nonneg_right ((hM.trans hM').trans_eq hval) hZ.le
    _ = _ := by
      dsimp [Z,C]
      field_simp
      ring

end Zeta23.Step4Compression.Analytic.GWIN
