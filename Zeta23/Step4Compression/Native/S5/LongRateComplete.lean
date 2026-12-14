import Zeta23.Step4Compression.Native.S5Prefix.PrefixTradeoff
import Zeta23.Step4Compression.Native.S5.LongRateBridge
import Zeta23.Step4Compression.Native.S5.ConditionalClosure

noncomputable section
open Real Set Filter
open scoped Topology
open Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

/-- S5.06d: actual long quotient has the original fixed-order rate.
The standard cutoff exponent is zero, not merely strictly below a
hypothetical positive displacement. Thus this also handles a=0. -/
theorem long_mobius_quotient_exact_rate (j : ℕ) (hj : 1≤j) :
    Tendsto (fun X : ℝ=>log (1+longStandard j X)/log X) atTop
      (𝓝 Zeta23.OPICATerminal.displacement) := by
  let α := standardAlpha j
  have hα := standard_alpha_bounds j hj
  obtain ⟨C,hC,herror,hupper⟩ := typeI_cutoff_exponent_tradeoff j α hj hα.1 hα.2
  let E := typeIErrorPrice j α C
  have hE : Tendsto (fun X=>log (1+E X)/log X) atTop (𝓝 0) := by
    apply log_rate_polylog_zero _ (4*C) 2 (by positivity)
    filter_upwards [eventually_admissible_X] with X hX
    have hT : 4≤log X := by simpa using Real.log_le_log (exp_pos (4:ℝ)) hX.1
    have hX0 : 0<X := (exp_pos _).trans_le hX.1
    have hw : log X-log (firstScale X)=2*log (log X) := by
      unfold firstScale
      rw [Real.log_div hX0.ne' (by positivity : (log X)^2≠0),Real.log_pow]
      ring
    have he : 1/2-2*(j:ℝ)*α=0 := standard_typeI_exponent_zero j hj
    refine ⟨(herror X hX).1,?_⟩
    dsimp [E,typeIErrorPrice]
    rw [he,Real.rpow_zero,mul_one,hw]
    have hw0 : 0 ≤ 2 * log (log X) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    have hw' : 2*log (log X)≤2*log X := by
      linarith [Real.log_le_self (show 0≤log X by linarith)]
    calc
      _ ≤ C*(2*log X)*(2*log X) := mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith) hC) hw' hw0 (by positivity)
      _ = _ := by ring
  apply long_mobius_quotient_exact_rate_of_subpower_error j E hj _ hE
  filter_upwards [eventually_admissible_X] with X hX
  exact herror X hX

theorem rh_of_long_mobius_cofinal_subpower_proved_rate (j : ℕ) (hj : 1≤j)
    (h : S5Abs j) : RiemannHypothesis :=
  rh_of_long_mobius_cofinal_subpower j hj (long_mobius_quotient_exact_rate j hj) h

theorem rh_of_long_mobius_strict_contraction_proved_rate (j : ℕ) (θ : ℝ)
    (hj : 1≤j) (hθ0 : 0≤θ) (hθ1 : θ<1) (h : S5Contract j θ) :
    RiemannHypothesis :=
  rh_of_long_mobius_strict_contraction j θ hj hθ0 hθ1
    (long_mobius_quotient_exact_rate j hj) h

end Zeta23.Step4Compression.Native.S5
