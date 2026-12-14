import Zeta23.Step4Compression.Native.S5Prefix.StrictSlack
import Zeta23.Step4Compression.Native.S5Prefix.OptimizedConfinement
import Zeta23.Step4Compression.Native.S5Prefix.UnboundedOrder

noncomputable section
open Real Set Filter
open scoped Topology
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5
open Zeta23.OPICATerminal
namespace Zeta23.Step4Compression.Native.S5Prefix

def maxPrefixPolylogPrice (j : ℕ) (X : ℝ) : ℝ :=
  (2:ℝ)^(j+1)*(log X)^(j+3)

/-- The square-root cofactor count pays alpha/2 and an explicit fixed
polylog factor; no cofactor count is silently treated as subpower. -/
theorem max_prefix_polylog_price (j : ℕ) (α X : ℝ)
    (hj : 1≤j) (hα : 0<α) (hα1 : α<1) (hX : admissibleX X) :
    longQuotient j α X≤ maxPrefixPolylogPrice j X*X^(α/2)*prefixMaxAll α X := by
  let T := log X
  let w := T-log (firstScale X)
  let K := cofactorCutoff α X
  let B := prefixMaxAll α X
  have hX0 : 0<X := (exp_pos _).trans_le hX.1
  have hT : 4≤T := by simpa [T] using Real.log_le_log (exp_pos (4:ℝ)) hX.1
  have hT0 : 0<T := by linarith
  have hT1 : 1≤T := by linarith
  have hw : w=2*log T := by
    dsimp [w,T,firstScale]
    rw [Real.log_div hX0.ne' (by positivity : (log X)^2≠0),Real.log_pow]
    ring
  have hw0 : 0≤w := sub_nonneg.mpr (log_first_scale_le X hX)
  have hw' : w≤2*T := by rw [hw]; linarith [Real.log_le_self hT0.le]
  have he : exp (w/2)=T := by rw [hw,show 2*log T/2=log T by ring,Real.exp_log hT0]
  have hfac : (1:ℝ)≤((j-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j-1)
  have hgreen : green j w≤T*w^(j-1) := by
    calc
      _ ≤ exp (w/2)*w^(j-1)/((j-1).factorial:ℝ) := causal_green_pow_bound j hj w hw0
      _ ≤ _ := by rw [he]; exact div_le_self (by positivity) hfac
  have hW : w*green j w≤(2:ℝ)^j*T^(j+1) := by
    calc
      _ ≤ w*(T*w^(j-1)) := mul_le_mul_of_nonneg_left hgreen hw0
      _ = (w^(j-1)*w)*T := by ring
      _ = w^j*T := by rw [←pow_succ,Nat.sub_add_cancel hj]
      _ ≤ (2*T)^j*T := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hw' j) hT0.le
      _ = _ := by rw [mul_pow,pow_succ]; ring
  have hKprice : (K:ℝ)≤X^α*T^2 := by
    calc
      _ ≤ X^α*T^(2*(1-α)) := actual_cofactor_cutoff_le α X hX
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX0.le _)
        rw [←Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hpow : (X^(α/2))^2=X^α := by
    rw [←Real.rpow_natCast (X^(α/2)) 2,←Real.rpow_mul hX0.le]
    congr 1 <;> push_cast <;> ring
  have hKs : sqrt (K:ℝ)≤X^(α/2)*T := by
    have hh := Real.sqrt_le_sqrt (show (K:ℝ)≤(X^(α/2)*T)^2 by
      rw [mul_pow,hpow]; exact hKprice)
    simpa only [Real.sqrt_sq (by positivity : 0≤X^(α/2)*T)] using hh
  have hB := prefix_max_all_nonneg α X
  have hg := (causal_green_nonneg_monotone j hj).2.2.1 w
  have hL := (long_quotient_le_prefix_max j α X hj hα hα1 hX).1
  calc
    _ ≤ 2*(w*green j w)*T*sqrt (K:ℝ)*B := by
      convert hL using 1 <;> ring
    _ ≤ 2*((2:ℝ)^j*T^(j+1))*T*(X^(α/2)*T)*B := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW (by norm_num)) hT0.le)
        hKs (sqrt_nonneg _) (by positivity)
    _ = _ := by dsimp [maxPrefixPolylogPrice,T,B]; rw [pow_succ,pow_add]; ring

/-- Cofinal logarithmic maximum bounds are received on the exact same
horizons as the Type I estimate. All three polylog/constant losses
are paid before choosing the cofinal point. -/
theorem displacement_le_of_prefix_cofinal_tradeoff (j : ℕ) (α b : ℝ)
    (hj : 1≤j) (hα : 0<α) (hα1 : α<1)
    (hB : ∀ ε>0,∀ B : ℝ,∃ X≥B,admissibleX X ∧
      log (1+prefixMaxAll α X)/log X≤b+ε) :
    displacement≤ max (max 0 (1/2-2*(j:ℝ)*α)) (b+α/2) := by
  let a := displacement
  let e := max 0 (1/2-2*(j:ℝ)*α)
  let c := max e (b+α/2)
  let F := maxPrefixPolylogPrice j
  obtain ⟨C,hC,hE,hEupper⟩ := typeI_cutoff_exponent_tradeoff j α hj hα hα1
  let E := typeIErrorPrice j α C
  have hRate := local_quotient_exact_rate j hj
  have hF : Tendsto (fun X=>log (1+F X)/log X) atTop (𝓝 0) := by
    apply log_rate_polylog_zero _ ((2:ℝ)^(j+1)) (j+3) (by positivity)
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX
    exact ⟨by dsimp [F,maxPrefixPolylogPrice]; positivity,le_rfl⟩
  have hconst : Tendsto (fun X : ℝ=>log 2/log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply cofinal_upper_le_eventual_lower_limit (fun X=>log (1+localQuotient j X)/log X) a c
  · intro ε hε
    obtain ⟨H,hH⟩ := eventually_atTop.mp
      (hRate.eventually (Ioi_mem_nhds (show a-ε<a by linarith)))
    exact ⟨H,fun X hX=>(hH X hX).le⟩
  · intro ε hε H
    let δ := ε/4
    have hδ : 0<δ := by dsimp [δ]; linarith
    obtain ⟨H',hH'⟩ := eventually_atTop.mp
      ((hEupper δ hδ).and ((hF.eventually (Iio_mem_nhds hδ)).and
        (hconst.eventually (Iio_mem_nhds hδ))))
    obtain ⟨X,hX,hXa,hBX⟩ := hB δ hδ (max H H')
    obtain ⟨hEX,hFX,hconstX⟩ := hH' X ((le_max_right _ _).trans hX)
    have hT : 4≤log X := by simpa using Real.log_le_log (exp_pos (4:ℝ)) hXa.1
    have hT0 : 0<log X := by linarith
    have hX0 : 0<X := (exp_pos _).trans_le hXa.1
    have hX1 : 1≤X := by simpa [Real.exp_log hX0] using Real.exp_le_exp.mpr hT0.le
    let D := localQuotient j X
    let L := longQuotient j α X
    let B := prefixMaxAll α X
    let P := X^(α/2)
    have hD0 : 0≤D := (quotient_l1_nonneg_and_approx j X _).1
    have hL0 : 0≤L := (quotient_l1_nonneg_and_approx j X _).1
    have hB0 : 0≤B := prefix_max_all_nonneg α X
    have hE0 : 0≤E X := (hE X hXa).1
    have hF0 : 0≤F X := by dsimp [F,maxPrefixPolylogPrice]; positivity
    have hP : 1≤P := by
      dsimp [P]
      rw [←Real.rpow_zero X]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by positivity)
    have hLprice : L≤F X*P*B := max_prefix_polylog_price j α X hj hα hα1 hXa
    have hLprod : 1+L≤(1+F X)*P*(1+B) := by
      have h₁ : 0≤F X*P := by positivity
      have h₂ : 0≤P*B := by positivity
      nlinarith only [hLprice,hP,h₁,h₂]
    have hlogL := Real.log_le_log (by linarith : 0<1+L) hLprod
    rw [Real.log_mul (by positivity : (1+F X)*P≠0) (by linarith : 1+B≠0),
      Real.log_mul (by linarith : 1+F X≠0) (by linarith : P≠0)] at hlogL
    have hlogP : log P=(α/2)*log X := by dsimp [P]; rw [Real.log_rpow hX0]
    rw [hlogP] at hlogL
    have hFX' := (div_lt_iff₀ hT0).mp hFX
    have hBX' := (div_le_iff₀ hT0).mp hBX
    have hEX' := (div_le_iff₀ hT0).mp hEX
    have hconst' := (div_lt_iff₀ hT0).mp hconstX
    have hLc : log (1+L)≤(c+2*δ)*log X := by
      have hh := mul_le_mul_of_nonneg_right (le_max_right e (b+α/2)) hT0.le
      change log (1+B)≤(b+δ)*log X at hBX'
      linarith only [hlogL,hFX',hBX',hh]
    have hEc : log (1+E X)≤(c+2*δ)*log X := by
      have hh := mul_le_mul_of_nonneg_right (le_max_left e (b+α/2)) hT0.le
      have hh' := mul_nonneg hδ.le hT0.le
      change log (1+E X)≤(e+δ)*log X at hEX'
      nlinarith only [hEX',hh,hh']
    have hLexp := exp_le_exp.mpr hLc
    have hEexp := exp_le_exp.mpr hEc
    rw [Real.exp_log (by linarith : 0<1+L)] at hLexp
    rw [Real.exp_log (by linarith : 0<1+E X)] at hEexp
    have hDiff := (abs_le.mp (hE X hXa).2).2
    have hDexp : 1+D≤2*exp ((c+2*δ)*log X) := by
      change D-L≤E X at hDiff
      linarith only [hLexp,hEexp,hDiff]
    have hlog := Real.log_le_log (by linarith : 0<1+D) hDexp
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hlog
    refine ⟨X,(le_max_left _ _).trans hX,?_⟩
    apply (div_le_iff₀ hT0).mpr
    dsimp [δ] at hlog hconst'
    nlinarith only [hlog,hconst',mul_nonneg hε.le hT0.le]

theorem displacement_le_of_all_alpha_contraction (j : ℕ) (θ : ℝ)
    (hj : 1≤j) (hθ : 0≤θ) (hθ1 : θ<1)
    (h : ∀ α : ℝ,0<α→α<1→maxContraction α θ) :
    displacement≤1/(2*(1+4*(j:ℝ)*(1-θ))) :=
  optimized_cutoff_confinement displacement θ j displacement_nonneg
    displacement_le_half hθ hθ1 hj (fun α hα hα1=>
      displacement_le_of_prefix_cofinal_tradeoff j α (θ*displacement) hj hα hα1
        (h α hα hα1))

/-- The order is fixed before each cofinal selection. No moving-order
claim is needed for either unbounded-order closure. -/
theorem rh_of_unbounded_fixed_order_prefix_max (θ : ℝ) (hθ : 0≤θ) (hθ1 : θ<1)
    (h : ∀ J : ℕ,∃ j : ℕ,max 1 J≤j ∧ maxContraction (standardAlpha j) θ) :
    RiemannHypothesis := by
  apply rh_of_unbounded_fixed_order_confinement θ hθ hθ1
  intro J
  obtain ⟨j,hj,hmax⟩ := h J
  have hj1 : 1≤j := (le_max_left _ _).trans hj
  have hα := standard_alpha_bounds j hj1
  have hh := displacement_le_of_prefix_cofinal_tradeoff j (standardAlpha j)
    (θ*displacement) hj1 hα.1 hα.2 hmax
  have hnonneg : 0 ≤ θ * displacement + standardAlpha j / 2 :=
    add_nonneg (mul_nonneg hθ displacement_nonneg) (div_nonneg hα.1.le (by norm_num))
  rw [standard_typeI_exponent_zero j hj1, max_self, max_eq_right hnonneg] at hh
  refine ⟨j,hj,?_⟩
  convert hh using 1
  unfold standardAlpha
  ring

theorem rh_of_unbounded_fixed_order_prefix_max_all_alpha (θ : ℝ)
    (hθ : 0≤θ) (hθ1 : θ<1)
    (h : ∀ J : ℕ,∃ j : ℕ,max 1 J≤j ∧
      ∀ α : ℝ,0<α→α<1→maxContraction α θ) : RiemannHypothesis := by
  apply rh_of_unbounded_optimized_confinement θ hθ hθ1
  intro J
  obtain ⟨j,hj,hmax⟩ := h J
  have hj1 : 1≤j := (le_max_left _ _).trans hj
  exact ⟨j,hj,fun α hα hα1=>displacement_le_of_prefix_cofinal_tradeoff j α
    (θ*displacement) hj1 hα hα1 (hmax α hα hα1)⟩

end Zeta23.Step4Compression.Native.S5Prefix
