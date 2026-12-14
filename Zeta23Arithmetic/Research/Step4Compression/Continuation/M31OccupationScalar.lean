import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M31 scalar receivers. The source occupation estimate, matrix
compression and actual Bessel--Hecke moments are separate obligations.
No imported RH terminal, proof qualification or supplier admission. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Integer pure-band dimension costs positive occupation error if
its expected occupation is at most q<1. -/
theorem m31_occupation_rank_price (q s m : ℝ) (k : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm : m ≤ q)
    (hk : (k : ℝ) ≤ s) :
    (1-q)*(k:ℝ) ≤ max (s-m) 0 := by
  by_cases h : k=0
  · subst k
    simpa using (le_max_right (s-m) (0:ℝ))
  · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hp := mul_nonneg hq0 (sub_nonneg.mpr hk1)
    have hbound : (1-q)*(k:ℝ) ≤ s-m := by nlinarith only [hp,hk,hm]
    exact hbound.trans (le_max_left _ _)

/-- A positive contraction with occupation s has squared trace moment u
at most min(s,s²). Charge only the positive error over the expected m. -/
theorem m31_occupation_square_cap (q s m u : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 ≤ s) (hm : m ≤ q)
    (hu1 : u ≤ s) (hu2 : u ≤ s^2) :
    u ≤ q*s + max (s-m) 0 := by
  by_cases hsq : s ≤ q
  · have hp := mul_nonneg hs (sub_nonneg.mpr hsq)
    have hz : (0:ℝ) ≤ max (s-m) 0 := le_max_right _ _
    nlinarith only [hp,hu2,hz]
  · have hq : q ≤ s := le_of_lt (lt_of_not_ge hsq)
    have hmax : max (s-m) 0 = s-m := max_eq_left (sub_nonneg.mpr (hm.trans hq))
    rw [hmax]
    by_cases hs1 : s ≤ 1
    · have hp := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hq)
      nlinarith only [hp,hu2,hm]
    · have hp := mul_nonneg hq0 (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hs1)))
      nlinarith only [hp,hu1,hm]

/-- Small expected bands cannot pass the M30 rank test once the actual
occupation-error and rank margins have been independently obtained. -/
theorem m31_narrow_band_rank_obstruction (b c nu delta ell : ℝ)
    (hb : 1000 ≤ b) (hc : 0 < c)
    (hnu : (99/100:ℝ)*c ≤ nu) (hdelta : delta ≤ c/100)
    (hell : nu-2*delta ≤ ell) :
    (99/200:ℝ)*c/b^2 < ell := by
  have hb0 : 0 < b := by linarith
  have hb2 : (1:ℝ) ≤ b^2 := by nlinarith only [hb,sq_nonneg (b-1000)]
  have hdiv : (99/200:ℝ)*c/b^2 ≤ (99/200:ℝ)*c := by
    apply (div_le_iff₀ (show 0 < b^2 by positivity)).mpr
    have hp := mul_nonneg (show 0 ≤ (99/200:ℝ)*c by positivity) (sub_nonneg.mpr hb2)
    nlinarith only [hp]
  linarith only [hnu,hdelta,hell,hdiv,hc]

/-- Separated bands with the M31 large aggregate mixing lower bound
cannot satisfy the M30 coarse-angle sufficient cost at kappa=2. -/
theorem m31_separated_band_cost_obstruction (b c nu delta W K : ℝ)
    (hb : 1000 ≤ b) (hc : 0 < c)
    (hnu : (99/100:ℝ)*c ≤ nu) (hdelta : delta ≤ c/100)
    (hw : (nu/2-delta)/2 ≤ W) (hK : (5/4:ℝ)*W ≤ K) :
    (4/25:ℝ)*c/b^2 < K := by
  have hb0 : 0 < b := by linarith
  have hb2 : (1:ℝ) ≤ b^2 := by nlinarith only [hb,sq_nonneg (b-1000)]
  have hdiv : (4/25:ℝ)*c/b^2 ≤ (4/25:ℝ)*c := by
    apply (div_le_iff₀ (show 0 < b^2 by positivity)).mpr
    have hp := mul_nonneg (show 0 ≤ (4/25:ℝ)*c by positivity) (sub_nonneg.mpr hb2)
    nlinarith only [hp]
  linarith only [hnu,hdelta,hw,hK,hdiv,hc]

/-- Exact one-dimensional spectral term of the two-band angle formula.
The matrix proof uses functional calculus for the compression of E. -/
theorem m31_two_band_angle_identity (t h : ℝ)
    (ht : 0 < t) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    1-(1+(t-1)*h)^2/(1+(t^2-1)*h) =
      (t-1)^2*h*(1-h)/(1+(t^2-1)*h) := by
  have hden : 0 < 1+(t^2-1)*h := by
    by_cases hz : h=0
    · simp [hz]
    · have hp := mul_pos (show 0 < t^2 by positivity) (lt_of_le_of_ne hh0 (Ne.symm hz))
      nlinarith only [hp,hh1]
  apply (eq_div_iff_mul_eq hden.ne').2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
  ring

/-- Necessary low-tail dimension bound from one invariant block's
actual lifted occupation. -/
theorem m31_low_band_tail (a r bad p : ℝ) (ha : 0 < a)
    (h : a/4*(r-bad) ≤ p) : r-4*p/a ≤ bad := by
  have hb : (r-bad)*a ≤ 4*p := by nlinarith only [h]
  have hq : r-bad ≤ 4*p/a := (le_div_iff₀ ha).2 hb
  linarith only [hq]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
