import Zeta23.Step4Compression.Native.S5Prefix.QuotientBounds
import Zeta23.Step4Compression.Native.S5.GreenEnvelope
import Zeta23.Step4Compression.Native.S5.WindowRates
import Zeta23.Step4Compression.Native.ParityInterpolation.FinitePopulation

noncomputable section
open Real Set Filter Finset
open scoped Topology BigOperators
open Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Native.ParityInterpolation
namespace Zeta23.Step4Compression.Native.S5Prefix

def quadPrice (j : ℕ) (α X : ℝ) : ℝ :=
  (log X-log (firstScale X))*green j (log X-log (firstScale X))*
    sqrt (∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),(log (k:ℝ))^2/k)

theorem eventually_admissible_X : ∀ᶠ X : ℝ in atTop,admissibleX X := by
  have h := (tendsto_exp_div_rpow_atTop (2:ℝ)).comp Real.tendsto_log_atTop
  have hA : Tendsto firstScale atTop atTop := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    simp [Function.comp_def,firstScale,Real.exp_log hx,Real.rpow_two]
  filter_upwards [eventually_ge_atTop (exp (4:ℝ)),hA.eventually_ge_atTop 2] with X hX hAX
  exact ⟨hX,hAX⟩

/-- The harmonic rather than the cardinality bound pays the full
quadratic prefix coefficient. Empty cofactor cells cost zero. -/
theorem quadratic_cofactor_weight_le (α X : ℝ) (hX : admissibleX X) :
    (∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),(log (k:ℝ))^2/k)≤(log X)^3 := by
  let K := cofactorCutoff α X
  let T := log X
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hT : 4≤T := by
    have h := Real.log_le_log (exp_pos (4:ℝ)) hX.1
    simpa [T] using h
  have hT0 : 0≤T := by linarith
  have hK : (K:ℝ)≤X := calc
    _ ≤ X/((cutoff α X+1:ℕ):ℝ) := Nat.floor_le (by positivity)
    _ ≤ X := div_le_self hX0.le (by exact_mod_cast (show 1≤cutoff α X+1 by omega))
  change (∑ k ∈ Finset.Icc 2 K,(log (k:ℝ))^2/k)≤T^3
  by_cases hk : 1≤K
  · have hh := harmonic_from_two_le_log K hk
    have hk0 : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
    have hlog := Real.log_le_log hk0 hK
    calc
      _ ≤ ∑ k ∈ Finset.Icc 2 K,T^2*((1:ℝ)/k) := by
        apply Finset.sum_le_sum
        intro k hk'
        have hk1 : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k from
          (by have := (Finset.mem_Icc.mp hk').1; omega))
        have hkX : (k:ℝ)≤X := (by exact_mod_cast (Finset.mem_Icc.mp hk').2 : (k:ℝ)≤K).trans hK
        have hkl := Real.log_le_log (by linarith : 0<(k:ℝ)) hkX
        have hkn := Real.log_nonneg hk1
        have hsq : (log (k:ℝ))^2≤T^2 := by
          exact pow_le_pow_left₀ hkn hkl 2
        simpa only [div_eq_mul_inv, one_mul] using div_le_div_of_nonneg_right hsq (Nat.cast_nonneg k)
      _ = T^2*(∑ k ∈ Finset.Icc 2 K,(1:ℝ)/k) := by rw [Finset.mul_sum]
      _ ≤ T^2*T := mul_le_mul_of_nonneg_left (hh.trans hlog) (sq_nonneg T)
      _ = T^3 := by ring
  · have hK0 : K=0 := by omega
    simp [hK0,pow_nonneg hT0]

/-- A fixed-order, explicit polylogarithmic majorant, uniform in α.
No smallness or cancellation of the signed prefix itself is used. -/
theorem quad_price_polylog (j : ℕ) (α X : ℝ) (hj : 1≤j)
    (hX : admissibleX X) :
    0≤quadPrice j α X ∧ quadPrice j α X≤(2:ℝ)^j*(log X)^(j+3) := by
  let T := log X
  let w := log X-log (firstScale X)
  let W := ∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),(log (k:ℝ))^2/k
  have hX0 : 0<X := (exp_pos _).trans_le hX.1
  have hT : 4≤T := by
    have h := Real.log_le_log (exp_pos (4:ℝ)) hX.1
    simpa [T] using h
  have hT0 : 0<T := by linarith
  have hw : w=2*log T := by
    dsimp [w,firstScale,T]
    rw [Real.log_div hX0.ne' (by positivity : (log X)^2≠0),Real.log_pow]
    ring
  have hw0 : 0≤w := by rw [hw]; exact mul_nonneg (by norm_num) (log_nonneg (by linarith))
  have hwT : w≤2*T := by rw [hw]; linarith [Real.log_le_self hT0.le]
  have he : exp (w/2)=T := by rw [hw,show 2*log T/2=log T by ring,Real.exp_log hT0]
  have hG := (causal_green_nonneg_monotone j hj).2.2.1 w
  have hW : 0≤W := by
    exact Finset.sum_nonneg (fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hWb : W≤T^3 := quadratic_cofactor_weight_le α X hX
  have hs : sqrt W≤T^2 := by
    have h := Real.sqrt_le_sqrt (show W≤(T^2)^2 by
      have hh := mul_le_mul_of_nonneg_left (show 1≤T by linarith) (pow_nonneg hT0.le 3)
      nlinarith only [hWb,hh])
    simpa [Real.sqrt_sq (sq_nonneg T)] using h
  have hfac : (1:ℝ)≤((j-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j-1)
  have hg : green j w≤T*w^(j-1) := calc
    _ ≤ exp (w/2)*w^(j-1)/((j-1).factorial:ℝ) := causal_green_pow_bound j hj w hw0
    _ ≤ T*w^(j-1) := by rw [he]; exact div_le_self (by positivity) hfac
  change 0≤w*green j w*sqrt W ∧ w*green j w*sqrt W≤(2:ℝ)^j*T^(j+3)
  refine ⟨mul_nonneg (mul_nonneg hw0 hG) (sqrt_nonneg _),?_⟩
  calc
    _ ≤ w*(T*w^(j-1))*T^2 := mul_le_mul
      (mul_le_mul_of_nonneg_left hg hw0) hs (sqrt_nonneg W) (by positivity)
    _ = (w^(j-1)*w)*T^3 := by ring
    _ = w^j*T^3 := by rw [← pow_succ,Nat.sub_add_cancel hj]
    _ ≤ (2*T)^j*T^3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hwT _) (by positivity)
    _ = _ := by rw [mul_pow,pow_add]; ring

/-- Elementary rate squeeze for a fixed power of log X. -/
theorem log_rate_polylog_zero (f : ℝ→ℝ) (K : ℝ) (m : ℕ) (hK : 0≤K)
    (h : ∀ᶠ X : ℝ in atTop,0≤f X ∧ f X≤K*(log X)^m) :
    Tendsto (fun X=>log (1+f X)/log X) atTop (𝓝 0) := by
  have hu : Tendsto (fun X : ℝ=>log (1+K)/log X+(m:ℝ)*(log (log X)/log X))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x:=log (1+K))).div_atTop Real.tendsto_log_atTop
    have h2 := (tendsto_const_nhds (x:=(m:ℝ))).mul
      (log_div_self_atTop_zero.comp Real.tendsto_log_atTop)
    simpa [Function.comp_def] using h1.add h2
  have hlo : Tendsto (fun _ : ℝ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hu
  · filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hf hX
    exact div_nonneg (log_nonneg (by linarith [hf.1])) (by linarith)
  · filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hf hX
    have hT : 0<log X := by linarith
    have hp : 1≤(log X)^m := one_le_pow₀ hX
    have hb : 1+f X≤(1+K)*(log X)^m := by linarith [hf.2]
    have hl := Real.log_le_log (by linarith [hf.1] : 0<1+f X) hb
    rw [Real.log_mul (by positivity : (1+K)≠0) (by positivity : (log X)^m≠0),Real.log_pow] at hl
    have hd := div_le_div_of_nonneg_right hl hT.le
    simpa [add_div,mul_div_assoc] using hd

/-- S5.P04 full fixed-order bound: both the original finite inequality
and the subpower rate of its actual prefactor. -/
theorem long_quotient_le_prefix_quad_and_subpower (j : ℕ) (α : ℝ)
    (hj : 1≤j) (hα0 : 0<α) (hα1 : α<1) :
    (∀ X : ℝ, admissibleX X→longQuotient j α X≤quadPrice j α X*sqrt (prefixQuad α X)) ∧
    Tendsto (fun X=>log (1+quadPrice j α X)/log X) atTop (𝓝 0) := by
  refine ⟨fun X hX=>long_quotient_le_prefix_quad j α X hj hα0 hα1 hX,?_⟩
  apply log_rate_polylog_zero (quadPrice j α) ((2:ℝ)^j) (j+3) (by positivity)
  filter_upwards [eventually_admissible_X] with X hX
  exact quad_price_polylog j α X hj hX

end Zeta23.Step4Compression.Native.S5Prefix
