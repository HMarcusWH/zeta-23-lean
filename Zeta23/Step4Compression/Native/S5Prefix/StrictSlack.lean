import Zeta23.Step4Compression.Native.S5Prefix.PrefixTradeoff
import Zeta23.Step4Compression.Native.S5.PrimitiveRates

noncomputable section
open Real Set Filter
open scoped Topology
open Zeta23.Step4Compression.Native.S5
namespace Zeta23.Step4Compression.Native.S5Prefix

/-- Strict rate gap for actual nonnegative quantities. The lower rate
and eventual upper exponent are used at the same horizon. -/
theorem strict_log_rate_error_stability (D L E : ℝ→ℝ) (a e : ℝ)
    (he : 0≤e) (hea : e<a)
    (h : ∀ᶠ X : ℝ in atTop,0≤D X ∧ 0≤L X ∧ 0≤E X ∧ |D X-L X|≤E X)
    (hD : Tendsto (fun X=>log (1+D X)/log X) atTop (𝓝 a))
    (hE : ∀ ε>0,∀ᶠ X : ℝ in atTop,log (1+E X)/log X≤e+ε) :
    Tendsto (fun X=>E X/D X) atTop (𝓝 0) ∧
    Tendsto (fun X=>log (1+L X)/log X) atTop (𝓝 a) := by
  let δ := (a-e)/3
  let b := a-δ
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hb : 0<b := by dsimp [b,δ]; linarith
  have hgap : e+δ-b= -δ := by dsimp [b,δ]; ring
  have hlow := hD.eventually (Ioi_mem_nhds (show b<a by dsimp [b]; linarith))
  have hpow := (tendsto_rpow_atTop hb).eventually_ge_atTop 2
  have hratio : ∀ᶠ X : ℝ in atTop,0<D X ∧ 0≤E X/D X ∧ E X/D X≤2*X^(-δ) := by
    filter_upwards [h,hE δ hδ,hlow,hpow,eventually_gt_atTop (1:ℝ)] with X hx hux hl hp hX
    obtain ⟨hD0,hL0,hE0,herr⟩ := hx
    have hX0 : 0<X := zero_lt_one.trans hX
    have hT : 0<log X := log_pos hX
    have hl' : b*log X<log (1+D X) := (lt_div_iff₀ hT).mp hl
    have hu' : log (1+E X)≤(e+δ)*log X := (div_le_iff₀ hT).mp hux
    have hd' := Real.exp_lt_exp.mpr hl'
    have he' := Real.exp_le_exp.mpr hu'
    rw [Real.exp_log (by linarith : 0<1+D X)] at hd'
    rw [Real.exp_log (by linarith : 0<1+E X)] at he'
    have hpD : exp (b*log X)=X^b := by rw [Real.rpow_def_of_pos hX0]; congr 1 <;> ring
    have hpE : exp ((e+δ)*log X)=X^(e+δ) := by
      rw [Real.rpow_def_of_pos hX0]; congr 1 <;> ring
    rw [hpD] at hd'
    rw [hpE] at he'
    have hd : X^b/2≤D X := by linarith
    have hd0 : 0<D X := by linarith
    refine ⟨hd0,div_nonneg hE0 hd0.le,?_⟩
    calc
      _ ≤ X^(e+δ)/D X := div_le_div_of_nonneg_right (by linarith) hd0.le
      _ ≤ X^(e+δ)/(X^b/2) := div_le_div_of_nonneg_left
        (Real.rpow_nonneg hX0.le _) (by positivity) hd
      _ = 2*X^(e+δ-b) := by rw [div_div_eq_mul_div, Real.rpow_sub hX0 (e+δ) b]; ring
      _ = _ := by rw [hgap]
  have hupper : Tendsto (fun X : ℝ=>2*X^(-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul (tendsto_rpow_neg_atTop hδ)
  have hrel : Tendsto (fun X=>E X/D X) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x:=(0:ℝ))) hupper
      (hratio.mono fun _ hx=>hx.2.1) (hratio.mono fun _ hx=>hx.2.2)
  refine ⟨hrel,?_⟩
  have hprice : Tendsto (fun X : ℝ=>log 2/log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlowlim : Tendsto (fun X=>log (1+D X)/log X-log 2/log X) atTop (𝓝 a) := by
    simpa using hD.sub hprice
  have huplim : Tendsto (fun X=>log (1+D X)/log X+log 2/log X) atTop (𝓝 a) := by
    simpa using hD.add hprice
  have hbnd : ∀ᶠ X : ℝ in atTop,
      log (1+D X)/log X-log 2/log X≤log (1+L X)/log X ∧
      log (1+L X)/log X≤log (1+D X)/log X+log 2/log X := by
    filter_upwards [h,hratio,hrel.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
      eventually_gt_atTop (1:ℝ)] with X hx hr hs hX
    obtain ⟨hD0,hL0,hE0,herr⟩ := hx
    have hEhalf : E X≤D X/2 := by
      have hh := (div_lt_iff₀ hr.1).mp hs
      linarith
    obtain ⟨hlo,hhi⟩ := abs_le.mp herr
    have h₁ : 1+D X≤2*(1+L X) := by linarith
    have h₂ : 1+L X≤2*(1+D X) := by linarith
    have h₁' := Real.log_le_log (by linarith : 0<1+D X) h₁
    have h₂' := Real.log_le_log (by linarith : 0<1+L X) h₂
    rw [Real.log_mul (by norm_num) (by linarith : 1+L X≠0)] at h₁'
    rw [Real.log_mul (by norm_num) (by linarith : 1+D X≠0)] at h₂'
    have hT : 0<log X := log_pos hX
    constructor
    · rw [←sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hT.le
    · rw [←add_div]
      exact div_le_div_of_nonneg_right (by linarith) hT.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim huplim
    (hbnd.mono fun _ hx=>hx.1) (hbnd.mono fun _ hx=>hx.2)

/-- S5.P07: the actual Type I error is negligible strictly below the
displacement. This theorem deliberately gives no equality-case inference. -/
theorem long_rate_of_strictly_smaller_typeI_error (j : ℕ) (α : ℝ)
    (hj : 1≤j) (hα : 0<α) (hα1 : α<1)
    (hstrict : max 0 (1/2-2*(j:ℝ)*α)<Zeta23.OPICATerminal.displacement) :
    ∃ C : ℝ,0≤C ∧
      (∀ X : ℝ,admissibleX X→
        |localQuotient j X-longQuotient j α X|≤typeIErrorPrice j α C X) ∧
      Tendsto (fun X=>typeIErrorPrice j α C X/localQuotient j X) atTop (𝓝 0) ∧
      Tendsto (fun X=>log (1+longQuotient j α X)/log X) atTop
        (𝓝 Zeta23.OPICATerminal.displacement) := by
  obtain ⟨C,hC,hE,hUpper⟩ := typeI_cutoff_exponent_tradeoff j α hj hα hα1
  refine ⟨C,hC,fun X hX=>(hE X hX).2,?_⟩
  apply strict_log_rate_error_stability _ _ _ _
    (max 0 (1/2-2*(j:ℝ)*α)) (le_max_left _ _) hstrict _
    (local_quotient_exact_rate j hj) hUpper
  filter_upwards [eventually_admissible_X] with X hX
  exact ⟨(quotient_l1_nonneg_and_approx j X _).1,
    (quotient_l1_nonneg_and_approx j X _).1,hE X hX⟩

end Zeta23.Step4Compression.Native.S5Prefix
