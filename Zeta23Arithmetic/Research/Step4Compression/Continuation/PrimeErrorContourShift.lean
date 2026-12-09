import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorRightLine
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorPerronRectangle
import Zeta23.RHReference.Perron.LiteralPerronShift
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorRampLines
import Zeta23.Step4Compression.Analytic.GWIN.FixedPrimePowerMargin

/-! Taking the infinite-height limit with the arithmetic pole and the actual
right-line source. The height-independent constant cancels before taking norms. -/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
open Zeta23.RHReference Zeta23.Step4Compression.Analytic.Perron

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Two integrable verticals and the two decaying horizontal edges shift the
centered arithmetic error to the real part of its left vertical integral. -/
theorem primeError_eq_left_line (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) {x β σ : ℝ} (hx : 0 < x)
    (hβ : 0 ≤ β) (hβσ : β < σ) (hσ1 : σ < 1)
    (hfree : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ},
      β < s.re → s ≠ 1 → χ.LFunction s ≠ 0)
    (left : Integrable fun t : ℝ => primeErrorPerronIntegrand d M x ((σ : ℂ) + t * I))
    (bottom : Tendsto (fun T : ℝ => HIntegral (primeErrorPerronIntegrand d M x) σ 2 (-T)) atTop (𝓝 0))
    (top : Tendsto (fun T : ℝ => HIntegral (primeErrorPerronIntegrand d M x) σ 2 T) atTop (𝓝 0)) :
    primeError d M x = (VerticalIntegral' (primeErrorPerronIntegrand d M x) σ).re := by
  let f := primeErrorPerronIntegrand d M x
  have rect : ∀ᶠ T : ℝ in atTop,
      RectangleIntegral' f ((σ : ℂ) - T*I) (((2 : ℝ) : ℂ) + T*I) =
      (Real.log x : ℂ) / (M.totient : ℂ) + logDerivMean d M 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    let z := (σ : ℂ) - T*I
    let w := (((2 : ℝ) : ℂ) + T*I)
    have hRe : z.re < w.re := by simp [z, w, Complex.mul_re]; linarith
    have hIm : z.im < w.im := by simp [z, w, Complex.mul_im]; linarith
    have inside : Rectangle z w ∈ 𝓝 (1 : ℂ) := by
      rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, uIoo_of_lt hRe, uIoo_of_lt hIm]
      simp [z, w, Complex.mul_re, Complex.mul_im, hT, hσ1]
    exact primeErrorPerron_rectangle_eq_residue d M hx hβ hfree
      (by simpa [z, Complex.mul_re] using hβσ) hRe.le hIm.le inside
  have shift := verticalIntegral'_sub_eq_of_rectangle_limit
    (primeError_integrable_right d M hd hc x hx) left bottom top rect
  have cent := primeError_eq_right_line d M hd hc x hx
  have center : primeError d M x = (VerticalIntegral' f 2).re -
      Real.log x / M.totient - (logDerivMean d M 1).re := by
    rw [verticalIntegral'_eq_height_integral]
    exact cent
  have e := congrArg Complex.re shift
  have hcast : ((Real.log x : ℂ) / (M.totient : ℂ)).re = Real.log x / M.totient := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  simp only [Complex.sub_re, Complex.add_re, hcast] at e
  change primeError d M x = (VerticalIntegral' f σ).re
  linarith

open Zeta23.Step4Compression.Analytic.GWIN

/-- At the line 43/48 the external seven-eighths nonvanishing theorem
suffices for a power tail of the actual centered error. -/
theorem primeError_power_tail_of_seven_eighths (hNV : SevenEighthsNonvanishing)
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d % 8 = 7) (hc : M.Coprime d) :
    FixedPowerTail (5/48) (primeError d M) := by
  obtain ⟨B,hB,hline⟩ := primeErrorPerron_left_line hNV d M hd hc
  let k := ‖(1 / (2 * (Real.pi : ℂ)))‖
  refine ⟨k*B+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hi,hb⟩ := hline x hx0
  have hbott : Tendsto (fun T : ℝ => HIntegral (primeErrorPerronIntegrand d M x)
      (43/48) 2 (-T)) atTop (𝓝 0) := by
    simpa only [HIntegral, neg_one_mul, Complex.ofReal_neg] using
      primeErrorPerron_horizontal hNV d M hd hc hx (ε := -1) (by norm_num)
  have htop : Tendsto (fun T : ℝ => HIntegral (primeErrorPerronIntegrand d M x)
      (43/48) 2 T) atTop (𝓝 0) := by
    simpa only [HIntegral, one_mul] using
      primeErrorPerron_horizontal hNV d M hd hc hx (ε := 1) (by norm_num)
  rw [primeError_eq_left_line d M hd hc hx0 (β := 7/8) (σ := 43/48)
      (by norm_num) (by norm_num) (by norm_num)
      (by intro N inst χ s hs hp; exact hNV χ hs (fun h => hp h.2)) hi hbott htop,
      verticalIntegral'_eq_height_integral]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ k * (B * x ^ (-(5/48 : ℝ))) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ (k*B+1) * x ^ (-(5/48 : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)

/-- The time 24T works simultaneously for the actual arithmetic pair and
all the permitted coefficients. The only analytic input is Family 003. -/
theorem linear_primeError_selector_of_seven_eighths (hNV : SevenEighthsNonvanishing)
    (P : Parameters) :
    ∀ᶠ T : ℝ in atTop, 24*T ∈ Set.Icc T (T^2) ∧ ∀ A ∈ Set.Icc 0 (Real.exp T),
      |primeError P.d P.N₀ (Real.exp (24*T)) - A*primeError P.d 1 (Real.exp (24*T))| ≤ Real.exp (-T) :=
  deterministic_linear_selector_abs_of_power_margin (α := 5/48) (by norm_num)
    (primeError_power_tail_of_seven_eighths hNV _ _ PrimeSevenModEight.mod_eight
      (P.coprime_N₁_d 0).coprime_mul_right)
    (primeError_power_tail_of_seven_eighths hNV _ _ PrimeSevenModEight.mod_eight P.d.coprime_one_left)

/-- The same zero-free input permits a second fixed time T². For T ≥ 24
the linear estimate at T²/24 controls the whole original coefficient range. -/
theorem quadratic_primeError_selector_of_seven_eighths (hNV : SevenEighthsNonvanishing)
    (P : Parameters) :
    ∀ᶠ T : ℝ in atTop, ∀ A ∈ Set.Icc 0 (Real.exp T),
      |primeError P.d P.N₀ (Real.exp (T^2)) - A*primeError P.d 1 (Real.exp (T^2))| ≤ Real.exp (-T) := by
  have grow : Tendsto (fun T : ℝ => T^2/24) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).atTop_div_const (by norm_num)
  filter_upwards [grow.eventually (linear_primeError_selector_of_seven_eighths hNV P),
    eventually_ge_atTop (24 : ℝ)] with T ht hT
  intro A hA
  have hscale : T ≤ T^2/24 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (by linarith : 0 ≤ T)]
  have he := ht.2 A ⟨hA.1,hA.2.trans (Real.exp_le_exp.mpr hscale)⟩
  rw [show 24*(T^2/24) = T^2 by ring] at he
  exact he.trans (Real.exp_le_exp.mpr (neg_le_neg hscale))

open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1

/-- A direct restricted S1/S2 route from the seven-eighths theorem. The
fixed 43/48 line includes κ=19/16; the selected-prime power is strict. -/
theorem populations_of_seven_eighths (hNV : SevenEighthsNonvanishing) :
    (∀ κ : ℝ, 19/16 ≤ κ → CountRich {d | Good κ d}) ∧
    (∀ β T : ℝ, 43/48 < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes,
      AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d:ℕ) 18480 x ≤ x ^ (β-1)) := by
  have h := populations_of_fixed_power_bound (α := 5/48) (by norm_num) (fun d hd =>
    primeError_power_tail_of_seven_eighths hNV d 18480 (allowed_prime_facts hd).1 (allowed_prime_facts hd).2)
  norm_num at h ⊢
  exact h

end Zeta23Arithmetic.Research.Step4Compression.Continuation
