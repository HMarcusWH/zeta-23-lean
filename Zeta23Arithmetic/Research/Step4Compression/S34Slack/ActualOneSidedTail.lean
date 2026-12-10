import Zeta23Arithmetic.Research.Step4Compression.S34Slack.OneSidedSecondScale
import Zeta23Arithmetic.Research.Step4Compression.Continuation.FixedPrimeBalancedSelector
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorContourShift

/-! Actual same-prime balanced windows from a one-sided second-scale tail.

The coefficient is exactly zero, chosen before every u. The first-scale input
still covers a complete cofinal [Y,Y^(3/2)] window with one fixed amplitude.
The source's FixedPowerTail(5/48) is used at its actual exponent, never renamed
as EighthPowerTail. The Family003 nonvanishing premise remains explicit.

Arithmetic source identities retain Alpöge / Claude / Anthropic attribution,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
Independent expanded literal fixtures were frozen before these candidates. -/
noncomputable section
open Real Set Filter
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Analytic.GWIN
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

/-- A fixed one-sided lower tail is sufficient. The same actual prime appears
at both moduli; no estimate on the modulus-one error is needed because A_x=0. -/
theorem balanced_of_pointwise_windows_lower_power (s α : ℝ) (d : Nat.Primes)
    (hs : 0 < s) (hα : 0 ≤ α) (hmargin : 1 / 2 - s ≤ (10 ^ 6 : ℝ) * α)
    (tail : ∃ D : ℝ, 0 < D ∧ ∀ᶠ y : ℝ in atTop,
      -primeError (d : ℕ) 18480 y ≤ D * y ^ (-α))
    (windows : PointwiseWindowGood s d) : balancedGood s d := by
  obtain ⟨D, hD, htail⟩ := tail
  have hbound := eventual_second_scale_lower_of_power
    (primeError (d : ℕ) 18480) α s D hα hmargin hD.le htail
  obtain ⟨X, hX⟩ := eventually_atTop.mp hbound
  obtain ⟨hd, C, hC, hall⟩ := windows
  refine ⟨hd, C + D, add_pos hC hD, ?_⟩
  intro B
  obtain ⟨Y, hY, hw⟩ := hall (max B X)
  refine ⟨Y, (max_le_max_right 2 (le_max_left B X)).trans hY, ?_⟩
  intro x hx
  have hx2 := (le_max_right _ (2 : ℝ)).trans (hY.trans hx.1)
  have hXx : X ≤ x :=
    (le_max_right B X).trans ((le_max_left _ _).trans (hY.trans hx.1))
  refine ⟨hs, add_pos hC hD, hx2, 0, le_rfl, (exp_pos _).le, ?_⟩
  intro u hu _
  have hn := hX x hXx u hu
  simpa only [zero_mul, add_zero, add_mul, sub_eq_add_neg] using
    add_le_add (hw x hx) hn

/-- The actual 43/48 contour's power 5/48 is ample at the second scale:
10^6*(5/48)=312500/3. No eighth-power tail is inferred. -/
theorem balanced_of_pointwise_windows_43_48_tail (s : ℝ) (d : Nat.Primes)
    (hs : 0 < s)
    (tail : FixedPowerTail (5 / 48) (primeError (d : ℕ) 18480))
    (windows : PointwiseWindowGood s d) : balancedGood s d := by
  obtain ⟨D, hD, htail⟩ := tail
  have lower : ∃ D : ℝ, 0 < D ∧ ∀ᶠ y : ℝ in atTop,
      -primeError (d : ℕ) 18480 y ≤ D * y ^ (-(5 / 48 : ℝ)) := by
    refine ⟨D, hD, ?_⟩
    filter_upwards [htail] with y hy
    exact (neg_le_abs _).trans hy
  apply balanced_of_pointwise_windows_lower_power s (5 / 48) d hs
    (by norm_num) _ lower windows
  norm_num <;> linarith

/-- Family003 remains a premise. The forward direction retains the original
M51 signed selector; the reverse direction uses the actual conditional
43/48 contour estimate and zero coefficient uniformly throughout the interval. -/
theorem balanced_good_iff_pointwise_windows_of_seven_eighths
    (hNV : SevenEighthsNonvanishing) (s : ℝ) (d : Nat.Primes) (hs : 0 < s) :
    balancedGood s d ↔ PointwiseWindowGood s d := by
  constructor
  · exact pointwise_window_good_of_balanced hs
  · intro windows
    obtain ⟨hd7, hcop⟩ := allowed_prime_facts windows.1
    exact balanced_of_pointwise_windows_43_48_tail s d hs
      (primeError_power_tail_of_seven_eighths hNV (d : ℕ) 18480 hd7 hcop) windows

/-- Literal S34S.08 population equivalence conditional only on the explicit
Family003 interface. The arithmetic CountRich population is still an input.
No fixed-prime selector is turned into a rich population by this theorem. -/
theorem balanced_supplier_iff_pointwise_population_of_seven_eighths
    (hNV : SevenEighthsNonvanishing) :
    independent_slack_or_balanced_supplier_balanced_windows_target ↔
      ∀ s : ℝ, 0 < s → CountRich {d : Nat.Primes | PointwiseWindowGood s d} := by
  change (∀ s : ℝ, 0 < s → CountRich {d : Nat.Primes | balancedGood s d}) ↔ _
  apply forall_congr'
  intro s
  apply imp_congr_right
  intro hs
  have hsets : {d : Nat.Primes | balancedGood s d} =
      {d : Nat.Primes | PointwiseWindowGood s d} := by
    ext d
    exact balanced_good_iff_pointwise_windows_of_seven_eighths hNV s d hs
  rw [hsets]

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
