import Zeta23.Step4Compression.Analytic.GWIN.GammaMoments
import Zeta23.Step4Compression.Analytic.GWIN.GammaTails

/-! A normalized Gamma-window proof using a fixed lower-tail tilt 6 and
upper-tail tilt 1. This is a separate alternative to the reviewed factorial
bound for the left tail; it does not call the old signed-window theorem.
All means retain their signs. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace Zeta23.Step4Compression.Analytic.GWIN

private theorem raw_gamma_integral (k : ℕ) (r : ℝ) (hr : 0<r) :
    (∫ v : ℝ in Ioi 0,v^k*exp (-r*v))=(k.factorial:ℝ)/r^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k:ℝ)+1) (r := r) (by positivity) hr
  rw [show (k:ℝ)+1-1=(k:ℝ) by ring] at h
  simp only [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have hcast : ((k:ℝ)+1) = ((k+1:ℕ):ℝ) := by simp
  rw [hcast, Real.rpow_natCast, one_div, inv_pow] at h
  rw [div_eq_mul_inv, mul_comm (k.factorial : ℝ)]
  simpa only [neg_mul] using h

private theorem raw_gamma_integrable (k : ℕ) (r : ℝ) (hr : 0<r) :
    IntegrableOn (fun v : ℝ=>v^k*exp (-r*v)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [raw_gamma_integral k r hr]
  positivity

theorem gamma_signed_mean_uniform (E E' : ℝ→ℝ) (R t X : ℝ) (k : ℕ)
    (hR : 0<R) (hX : 0≤X)
    (hE : momentBound E R t) (hE' : momentBound E' R t) :
    |∫ v in Ioi 0,v^k*exp (-3*v)*(E v-X*E' v)| /
      ((k.factorial:ℝ)/3^(k+1))≤3*t*(1+X)*(3/R)^k := by
  obtain ⟨iE,bE⟩ := hE.2 k
  obtain ⟨iE',bE'⟩ := hE'.2 k
  have heq : (∫ v in Ioi 0,v^k*exp (-3*v)*(E v-X*E' v)) =
      (∫ v in Ioi 0,v^k*exp (-3*v)*E v)-
        X*(∫ v in Ioi 0,v^k*exp (-3*v)*E' v) := by
    have hh : (fun v : ℝ=>v^k*exp (-3*v)*(E v-X*E' v)) =
        fun v=>v^k*exp (-3*v)*E v-X*(v^k*exp (-3*v)*E' v) := by
      funext v; ring
    rw [hh,integral_sub iE (iE'.const_mul X),integral_const_mul]
  have hraw := gamma_signed_mean_uniform_scalar _ _ X
      ((k.factorial:ℝ)*t/R^k) hX bE bE'
  have hZ : 0<(k.factorial:ℝ)/3^(k+1) := by positivity
  rw [heq]
  calc
    _ ≤ ((1+X)*((k.factorial:ℝ)*t/R^k))/((k.factorial:ℝ)/3^(k+1)) :=
      div_le_div_of_nonneg_right hraw hZ.le
    _ = _ := by
      rw [div_pow,pow_succ]
      field_simp [show (k.factorial:ℝ)≠0 by positivity,hR.ne'] <;> ring

/-- Two explicit, fixed tilted Gamma budgets. Neither a factorial asymptotic
nor a moving exponential tilt is required. -/
theorem gamma_tilt_budgets (R : ℝ) (hR : 3<R) :
    ∀ᶠ t : ℝ in atTop, let k := Nat.ceil (t^2/9)
    9≤t ∧ Real.log 3≤t ∧
    6*exp (2*t)*(3/R)^k≤exp (-t)/4 ∧
    exp (7*t)*(1/2:ℝ)^(k+1)≤exp (-t)/8 ∧
    exp (3*t-t^2)*3^(k+1)≤exp (-t)/8 := by
  let c : ℝ := log R-log 3
  have hc : 0<c := sub_pos.mpr (Real.log_lt_log (by norm_num) hR)
  have hc2 : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (9:ℝ),eventually_ge_atTop (log 3),
    eventually_ge_atTop (45/c),eventually_ge_atTop (90/log 2),
    eventually_ge_atTop (log 6+log 4),eventually_ge_atTop (log 8)] with t ht ht3 htc ht2 ht64 ht8
  let k := Nat.ceil (t^2/9)
  have hk : t^2/9≤(k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ)<t^2/9+1 := Nat.ceil_lt_add_one (by positivity)
  have ht0 : 0≤t := by linarith
  have htc' : 45≤t*c := (div_le_iff₀ hc).1 htc
  have hck : 5*t≤(k:ℝ)*c := by
    have h1 := mul_le_mul_of_nonneg_right htc' ht0
    have h2 := mul_le_mul_of_nonneg_right hk hc.le
    nlinarith only [h1,h2]
  have ht2' : 90≤t*log 2 := (div_le_iff₀ hc2).1 ht2
  have h2k : 10*t≤((k:ℝ)+1)*log 2 := by
    have h1 := mul_le_mul_of_nonneg_right ht2' ht0
    have h2 := mul_le_mul_of_nonneg_right hk hc2.le
    nlinarith only [h1,h2,hc2]
  have hlog3 : log (3:ℝ)≤2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
    linarith
  have h3k : ((k:ℝ)+1)*log 3≤2*(t^2/9+2) := by
    have h1 := mul_le_mul_of_nonneg_left hlog3 (show 0≤(k:ℝ)+1 by positivity)
    linarith only [h1,hk']
  have htquad : 5*t+4≤(7/9:ℝ)*t^2 := by
    have h := mul_nonneg (show 0≤t-9 by linarith) (show 0≤t by linarith)
    nlinarith only [h,ht]
  have hmean : 6*exp (2*t)*(3/R)^k≤exp (-t)/4 := by
    have hpow : (3/R)^k=exp (-(k:ℝ)*c) := by
      rw [← Real.exp_log (show 0<3/R by positivity),← Real.exp_nat_mul,
        Real.log_div (by norm_num) (by linarith : R≠0)]
      congr 1; dsimp [c]; ring
    rw [hpow,← Real.exp_log (show (0:ℝ)<6 by norm_num),← Real.exp_add,← Real.exp_add,
      ← Real.exp_log (show (0:ℝ)<4 by norm_num),← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith only [hck,ht64,ht]
  have hleft : exp (7*t)*(1/2:ℝ)^(k+1)≤exp (-t)/8 := by
    have hpow : (1/2:ℝ)^(k+1)=exp (-((k:ℝ)+1)*log 2) := by
      rw [← Real.exp_log (show (0:ℝ)<1/2 by norm_num),← Real.exp_nat_mul,
        Real.log_div (by norm_num) (by norm_num),Real.log_one,Nat.cast_succ]
      congr 1; ring
    rw [hpow,← Real.exp_add,← Real.exp_log (show (0:ℝ)<8 by norm_num),← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith only [h2k,ht8,ht]
  have hright : exp (3*t-t^2)*3^(k+1)≤exp (-t)/8 := by
    have hpow : (3:ℝ)^(k+1)=exp (((k:ℝ)+1)*log 3) := by
      rw [← Real.exp_log (show (0:ℝ)<3 by norm_num),← Real.exp_nat_mul,Nat.cast_succ,Real.log_exp]
    rw [hpow,← Real.exp_add,← Real.exp_log (show (0:ℝ)<8 by norm_num),← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith only [h3k,htquad,ht8]
  exact ⟨ht,ht3,hmean,hleft,hright⟩

/-- The complete eventual signed-mean estimate at the frozen quadratic
order. The common radius is fixed before the clock, and the threshold is
uniform for every coefficient in the full interval `[0, exp t]`. -/
theorem gamma_signed_mean_uniform_eventually (E E' : ℝ→ℝ) (R : ℝ)
    (hR : 3<R)
    (hM : ∀ᶠ t : ℝ in atTop, momentBound E R t ∧ momentBound E' R t) :
    ∀ᶠ t : ℝ in atTop, ∀ X∈Icc 0 (exp t),
      let k := Nat.ceil (t^2/9)
      let Z : ℝ := (k.factorial:ℝ)/3^(k+1)
      |∫ v in Ioi 0,v^k*exp (-3*v)*(E v-X*E' v)|/Z ≤
        3*t*(1+X)*(3/R)^k ∧
      3*t*(1+X)*(3/R)^k ≤ exp (-t)/4 := by
  filter_upwards [hM,gamma_tilt_budgets R hR] with t hm ht X hX
  let k := Nat.ceil (t^2/9)
  obtain ⟨ht9,_,hmean,_,_⟩ := ht
  have ht0 : 0≤t := by linarith
  refine ⟨gamma_signed_mean_uniform E E' R t X k (by linarith) hX.1 hm.1 hm.2,?_⟩
  have htx : t≤exp t := by linarith [Real.add_one_le_exp t]
  have h1x : 1+X≤2*exp t := by
    linarith [hX.2,Real.one_le_exp_iff.mpr ht0]
  have hscalar : 3*t*(1+X)*(3/R)^k≤6*exp (2*t)*(3/R)^k := by
    have hh := mul_le_mul htx h1x (by linarith [hX.1]) (Real.exp_pos _).le
    have hpow : 0≤(3/R)^k := by positivity
    have he : exp t*exp t=exp (2*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    apply mul_le_mul_of_nonneg_right _ hpow
    rw [← he]
    nlinarith only [hh]
  exact hscalar.trans hmean

private theorem gamma_growth_budget (t X : ℝ) (ht : 0≤t) (ht3 : log 3≤t)
    (hX : 0≤X) (hX' : X≤exp t) :
    t*(1+X)+1≤exp (3*t) := by
  have he : 1≤exp t := Real.one_le_exp_iff.mpr ht
  have ht' : t≤exp t := by linarith [Real.add_one_le_exp t]
  have h3 : 3≤exp t := by
    have h := Real.exp_le_exp.mpr ht3
    simpa only [Real.exp_log (show (0:ℝ)<3 by norm_num)] using h
  have h1 : t*(1+X)≤exp t*(1+exp t) :=
    mul_le_mul ht' (by linarith) (by linarith) (Real.exp_pos _).le
  have h2 : exp t*(1+exp t)+1≤3*(exp t)^2 := by
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr he) (Real.exp_pos t).le]
  have h3' := mul_le_mul_of_nonneg_right h3 (sq_nonneg (exp t))
  have hcube : exp t*(exp t)^2=exp (3*t) := by
    rw [pow_two,← mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 1; ring
  linarith only [h1,h2,h3',hcube]

/-- Same exact source theorem as the original signed window, but a new proof
using normalized Gamma mean and fixed tilted tail masses. -/
theorem exists_window_sub_mul_le_gamma (E E' : ℝ→ℝ) (r r' : ℂ→ℂ)
    (h : IsPolar E r) (h' : IsPolar E' r') :
    ∀ᶠ t : ℝ in atTop, ∀ X∈Icc 0 t.exp,
      ∃ u∈Icc t (t^2),E u-X*E' u≤(-t).exp := by
  obtain ⟨R,hR,_,hM⟩ := common_polar_moment_radius E E' r r' h h'
  filter_upwards [hM,gamma_tilt_budgets R hR] with t hm ht X hX
  let k := Nat.ceil (t^2/9)
  obtain ⟨ht9,ht3,hmean,hleft,hright⟩ := ht
  have ht0 : 0≤t := by linarith
  let Z : ℝ := (k.factorial:ℝ)/3^(k+1)
  have hZ : 0<Z := by dsimp [Z]; positivity
  let q := exp (-t)
  let H : ℝ→ℝ := fun v=>E v-X*E' v
  let W : ℝ→ℝ := fun v=>v^k*exp (-3*v)
  let M := ∫ v in Ioi 0,W v*H v
  have hraw := gamma_signed_mean_uniform E E' R t X k (by linarith) hX.1 hm.1 hm.2
  change |M|/Z≤3*t*(1+X)*(3/R)^k at hraw
  have htx : t≤exp t := by linarith [Real.add_one_le_exp t]
  have h1x : 1+X≤2*exp t := by linarith [hX.2,Real.one_le_exp_iff.mpr ht0]
  have hmean' : 3*t*(1+X)*(3/R)^k≤6*exp (2*t)*(3/R)^k := by
    have hh := mul_le_mul htx h1x (by linarith [hX.1]) (Real.exp_pos _).le
    have hpow : 0≤(3/R)^k := by positivity
    have he : exp t*exp t=exp (2*t) := by rw [← Real.exp_add]; congr 1; ring
    apply mul_le_mul_of_nonneg_right _ hpow
    rw [← he]
    nlinarith only [hh]
  have hMabs : |M|≤q*Z/4 := by
    have hh := (div_le_iff₀ hZ).1 (hraw.trans (hmean'.trans hmean))
    dsimp [q]; linarith
  let LL : ℝ→ℝ := fun v=>exp (7*t)*(v^k*exp (-6*v))
  let UU : ℝ→ℝ := fun v=>exp (3*t-t^2)*(v^k*exp (-v))
  have hL : (∫ v in Ioi 0,LL v)≤q*Z/8 := by
    have hh : (∫ v in Ioi 0,LL v)=Z*(exp (7*t)*(1/2:ℝ)^(k+1)) := by
      dsimp [LL,Z]
      rw [integral_const_mul,raw_gamma_integral k 6 (by norm_num),div_pow,one_pow]
      have hpow : (6:ℝ)^(k+1)=3^(k+1)*2^(k+1) := by rw [← mul_pow]; norm_num
      rw [hpow]; field_simp <;> ring
    rw [hh]
    have := mul_le_mul_of_nonneg_left hleft hZ.le
    dsimp [q]; linarith
  have hU : (∫ v in Ioi 0,UU v)≤q*Z/8 := by
    have hh : (∫ v in Ioi 0,UU v)=Z*(exp (3*t-t^2)*3^(k+1)) := by
      dsimp [UU,Z]
      rw [integral_const_mul]
      have hi : (∫ v : ℝ in Ioi 0,v^k*exp (-v))=(k.factorial:ℝ) := by
        simpa using raw_gamma_integral k 1 (by norm_num)
      rw [hi]; field_simp <;> ring
    rw [hh]
    have := mul_le_mul_of_nonneg_left hright hZ.le
    dsimp [q]; linarith
  have hW : IntegrableOn W (Ioi 0) := raw_gamma_integrable k 3 (by norm_num)
  have hWi : (∫ v in Ioi 0,W v)=Z := raw_gamma_integral k 3 (by norm_num)
  have hH : IntegrableOn (fun v=>W v*H v) (Ioi 0) := by
    have he : (fun v=>W v*H v)=(fun v=>W v*E v-X*(W v*E' v)) := by
      funext v; dsimp [H]; ring
    rw [he]
    exact (hm.1.2 k).1.sub ((hm.2.2 k).1.const_mul X)
  have hLL : IntegrableOn LL (Ioi 0) :=
    (raw_gamma_integrable k 6 (by norm_num)).const_mul _
  have hUU : IntegrableOn UU (Ioi 0) := by
    have hi := raw_gamma_integrable k 1 (by norm_num)
    have he : (fun v : ℝ => v^k*exp (-(1:ℝ)*v)) = fun v => v^k*exp (-v) := by
      funext v
      rw [neg_mul,one_mul]
    rw [he] at hi
    exact hi.const_mul _
  have hneg : ∀ v≥0, -(H v-q)≤exp (3*t+v) := by
    intro v hv
    have hE := (abs_le.mp (hm.1.1 v hv)).1
    have hE' := (abs_le.mp (hm.2.1 v hv)).2
    have hEX := mul_le_mul_of_nonneg_left hE' hX.1
    have hq : q≤exp v := Real.exp_le_exp.mpr (by linarith)
    have hC := gamma_growth_budget t X ht0 ht3 hX.1 hX.2
    have hCv := mul_le_mul_of_nonneg_right hC (Real.exp_pos v).le
    rw [← Real.exp_add] at hCv
    dsimp [H]
    nlinarith only [hE,hEX,hq,hCv]
  by_contra hn
  have hno : ∀ v∈Icc t (t^2), q≤H v := by
    intro v hv
    exact le_of_not_ge (fun hh=>hn ⟨v,hv,hh⟩)
  have hpoint : ∀ v∈Ioi (0:ℝ),
      0≤LL v+UU v+(W v*H v-q*W v) := by
    intro v hv
    have hv0 : 0≤v := hv.le
    have hW0 : 0≤W v := by dsimp [W]; positivity
    have hL0 : 0≤LL v := by dsimp [LL]; positivity
    have hU0 : 0≤UU v := by dsimp [UU]; positivity
    by_cases hlt : v<t
    · have hneg' := mul_le_mul_of_nonneg_left (hneg v hv0) hW0
      have hbound : W v*exp (3*t+v)≤LL v := by
        dsimp [W,LL]
        have he : exp (-3*v)*exp (3*t+v)≤exp (7*t)*exp (-6*v) := by
          rw [← Real.exp_add,← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith
        have := mul_le_mul_of_nonneg_left he (pow_nonneg hv0 k)
        nlinarith only [this]
      nlinarith only [hneg',hbound,hU0]
    · by_cases hgt : t^2<v
      · have hneg' := mul_le_mul_of_nonneg_left (hneg v hv0) hW0
        have hbound : W v*exp (3*t+v)≤UU v := by
          dsimp [W,UU]
          have he : exp (-3*v)*exp (3*t+v)≤exp (3*t-t^2)*exp (-v) := by
            rw [← Real.exp_add,← Real.exp_add]
            apply Real.exp_le_exp.mpr
            linarith
          have := mul_le_mul_of_nonneg_left he (pow_nonneg hv0 k)
          nlinarith only [this]
        nlinarith only [hneg',hbound,hL0]
      · have hh := mul_le_mul_of_nonneg_right (hno v ⟨le_of_not_gt hlt,le_of_not_gt hgt⟩) hW0
        nlinarith only [hh,hL0,hU0]
  have hI : 0≤∫ v in Ioi 0,LL v+UU v+(W v*H v-q*W v) :=
    setIntegral_nonneg measurableSet_Ioi hpoint
  have hI_eq : (∫ v in Ioi 0,LL v+UU v+(W v*H v-q*W v)) =
      (∫ v in Ioi 0,LL v)+(∫ v in Ioi 0,UU v)+(M-q*Z) := by
    dsimp only [M]
    calc
      _ = (∫ v in Ioi 0,LL v+UU v)+(∫ v in Ioi 0,W v*H v-q*W v) := by
        simpa only [Pi.add_apply,Pi.sub_apply] using
          integral_add (hLL.add hUU) (hH.sub (hW.const_mul q))
      _ = _ := by
        rw [integral_add hLL hUU,integral_sub hH (hW.const_mul q),
          integral_const_mul q W,hWi]
  rw [hI_eq] at hI
  have hpos : 0<q*Z := mul_pos (Real.exp_pos _) hZ
  linarith only [hL,hU,(abs_le.mp hMabs).2,hI,hpos]

end Zeta23.Step4Compression.Analytic.GWIN
