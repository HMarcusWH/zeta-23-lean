import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorRightLine
import Zeta23.RHReference.Perron.LiteralPerronShift

/-! The finite part of the arithmetic Dirichlet series is real at one. Thus
the centered real error embeds as the exact complex right contour integral. -/

noncomputable section
open Real Complex DirichletCharacter Filter Set
open scoped Topology
open Zeta23.RHReference Zeta23.Step4Compression.Analytic.Perron

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- All the arithmetic Dirichlet coefficients are real. Passing to one
from the right preserves the reality of the regular finite part. -/
theorem logDerivMean_one_im_eq_zero (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) : (logDerivMean d M 1).im = 0 := by
  have realAbove (u : ℝ) (hu : 1 < u) : (logDerivMean d M (u : ℂ)).im = 0 := by
    let f := fun n => (lambdaClass d M n : ℂ)
    have hsum : LSeriesSummable f (u : ℂ) := (lambdaClass_character_series d M (s := (u : ℂ)) hu).LSeriesSummable
    have term (n : ℕ) : (LSeries.term f (u:ℂ) n).im = 0 := by
      by_cases hn : n = 0
      · simp [hn]
      · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
        change (((lambdaClass d M n : ℝ) : ℂ) / (((n : ℝ)^u : ℝ) : ℂ)).im = 0
        rw [← Complex.ofReal_div, Complex.ofReal_im]
    have h : (LSeries f (u : ℂ)).im = 0 := by
      rw [LSeries,Complex.im_tsum hsum]
      simp_rw [term]
      simp
    rw [show LSeries f (u : ℂ) = _ from lambdaClass_series_pole_and_regular d M hd hc (s := (u : ℂ)) hu] at h
    have hp : (1 / ((u:ℂ)-1)) / (M.totient : ℂ) = ((1/(u-1)/M.totient : ℝ) : ℂ) := by push_cast; rfl
    have hm : 1 / (M.totient : ℂ) = ((1/M.totient : ℝ) : ℂ) := by push_cast; rfl
    simpa only [hp,hm,Complex.add_im,Complex.ofReal_im,zero_add,add_zero] using h
  have hL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : AnalyticAt ℂ (logDeriv (entireL χ)) 1 :=
    (analyticAt_entireL χ 1).deriv.div (analyticAt_entireL χ 1) (entireL_ne_zero χ (by simp))
  have hA : AnalyticAt ℂ (logDerivMean d M) 1 := by
    unfold logDerivMean
    exact ((Finset.analyticAt_fun_sum _ fun ξ _ =>
      (hL (quadTwist ξ d)).sub (hL ξ)).sub analyticAt_const).div_const
  have hor : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝 (1:ℝ)) (𝓝 (1:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto (x := (1:ℝ))
  have ht : Tendsto (fun u : ℝ => (logDerivMean d M (u:ℂ)).im) (𝓝[>] (1:ℝ)) (𝓝 (logDerivMean d M 1).im) :=
    ((Complex.continuous_im.tendsto _).comp (hA.continuousAt.tendsto.comp hor)).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (realAbove u hu).symm

/-- The normalized complex right-line integral contains the real arithmetic
error and both complex centering terms exactly. -/
theorem primeError_complex_right_line (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) (x : ℝ) (hx : 0 < x) :
    VerticalIntegral' (primeErrorPerronIntegrand d M x) 2 =
      (primeError d M x : ℂ) + ((Real.log x : ℂ) / (M.totient : ℂ) + logDerivMean d M 1) := by
  rw [verticalIntegral'_eq_height_integral]
  change (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, primeErrorPerronIntegrand d M x (perronRightLine t)) = _
  rw [primeError_right_line_finite_sum d M hd hc x hx, primeError_centered_kernel d M x hx]
  have hreal : ((logDerivMean d M 1).re : ℂ) = logDerivMean d M 1 := by
    apply Complex.ext
    · simp
    · simp [logDerivMean_one_im_eq_zero d M hd hc]
  push_cast
  rw [hreal]
  ring

end Zeta23Arithmetic.Research.Step4Compression.Continuation
