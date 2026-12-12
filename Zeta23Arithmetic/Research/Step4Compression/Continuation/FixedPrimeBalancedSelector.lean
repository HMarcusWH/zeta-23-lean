import Zeta23.Step4Compression.Analytic.GWIN.FixedPrimeTail
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26Downstream

/-! The two deterministic choices use explicit fixed-conductor analytic inputs.
The cofinal converse also has an unconditional arithmetic proof using M51. -/
noncomputable section
open Real Set Filter Parameters
open Zeta23.Step4Compression.Analytic.GWIN Zeta23.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

private theorem restricted_of_fixed_pair_windows
    (hw : ∀ P : Parameters, FixedPairWindow (primeError P.d P.N₀) (primeError P.d 1)) :
    M50RestrictedSelector := by
  intro P
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [hw P,eventually_ge_atTop (0:ℝ)] with T ht hT
  intro A hA
  obtain ⟨u,hu,h⟩ := ht A (by simpa using hA)
  exact ⟨u,hu,h.trans (Real.exp_le_exp.mpr (by linarith))⟩

theorem m50_restricted_of_stretched_exponential
    (h : ∀ P : Parameters, StretchedExponentialTail (primeError P.d P.N₀) ∧
      StretchedExponentialTail (primeError P.d 1)) : M50RestrictedSelector :=
  restricted_of_fixed_pair_windows fun P =>
    fixed_pair_window_of_stretched_exponential (h P).1 (h P).2

theorem m50_restricted_of_eighth_power
    (h : ∀ P : Parameters, EighthPowerTail (primeError P.d P.N₀) ∧
      EighthPowerTail (primeError P.d 1)) : M50RestrictedSelector :=
  restricted_of_fixed_pair_windows fun P =>
    fixed_pair_window_of_eighth_power (h P).1 (h P).2

theorem m50_schedule_of_eighth_power
    (h : ∀ P : Parameters, EighthPowerTail (primeError P.d P.N₀) ∧
      EighthPowerTail (primeError P.d 1)) : M50SelectorSchedule :=
  m50_schedule_of_restricted (m50_restricted_of_eighth_power h)

/-- The arithmetic selector alone eliminates the second-scale coefficient in an
eventual parameter balance. The exponent gap absorbs its fixed amplitude. -/
theorem parameter_upper_of_fixed_pair_window (supply : ParameterBalanced) (P : Parameters)
    (win : FixedPairWindow (primeError P.d P.N₀) (primeError P.d 1))
    (η : ℝ) (hη : 0<η) : ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x^(-1/2+η) := by
  let s := η/2
  have hs : 0<s := by dsimp [s]; positivity
  obtain ⟨C,_,hb⟩ := supply P s hs
  obtain ⟨X,hX⟩ := eventual_strict_power_gap (-1/2+η) (-1/2+s) (C+1)
    (by dsimp [s]; linarith)
  filter_upwards [hb,first_scale_of_balance (C:=C) hs win,eventually_ge_atTop X] with x hx hw hxX
  obtain ⟨_,A,hA,hAt,hall⟩ := hx
  exact (hw A ⟨hA,hAt⟩ (fun u hu => hall u hu.1 hu.2)).trans (hX x hxX).le

/-- The prime and window are fixed before x varies through the complete interval. -/
def PointwiseWindowGood (s : ℝ) (d : Nat.Primes) : Prop :=
  AllowedPrime d ∧ ∃ C : ℝ, 0<C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
    ∀ x ∈ Icc Y (Y^(3/2:ℝ)), primeError (d:ℕ) 18480 x ≤ C*x^(-1/2+s)

/-- M51 supplies the signed window on the actual prime pair without a new
fixed-conductor estimate. This direction holds for every positive exponent. -/
theorem pointwise_window_good_of_balanced {s : ℝ} {d : Nat.Primes}
    (hs : 0<s) (h : balancedGood s d) : PointwiseWindowGood s d := by
  obtain ⟨hd,C,hC,hall⟩ := h
  obtain ⟨h8,hcop⟩ := allowed_prime_facts hd
  have win : FixedPairWindow (primeError (d:ℕ) 18480) (primeError (d:ℕ) 1) :=
    m51_original_signed_window _ _ _ _ (isPolar_primeError h8 hcop)
      (isPolar_primeError h8 d.1.coprime_one_left)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (first_scale_of_balance (C:=C) hs win)
  refine ⟨hd,C+1,by linarith,?_⟩
  intro B
  obtain ⟨Y,hY,hw⟩ := hall (max B X)
  refine ⟨Y,?_,?_⟩
  · exact (max_le_max_right 2 (le_max_left B X)).trans hY
  · intro x hx
    have hXx : X≤x := (le_max_right B X).trans ((le_max_left _ _).trans (hY.trans hx.1))
    obtain ⟨A,hA,hAt,hbal⟩ := (hw x hx).2.2.2
    exact hX x hXx A ⟨hA,hAt⟩ fun u hu => hbal u hu.1 hu.2

/-- An eighth-power *absolute* tail is used only at the second scale.
The first-scale upper is the original one-sided, complete-window statement. -/
theorem balanced_of_pointwise_window_good {s : ℝ} {d : Nat.Primes} (hs : 0<s)
    (tail : EighthPowerTail (primeError (d:ℕ) 18480))
    (h : PointwiseWindowGood s d) : balancedGood s d := by
  obtain ⟨hd,C,hC,hall⟩ := h
  obtain ⟨D,hD,hbound⟩ := late_second_scale_bound hs tail
  obtain ⟨X,hX⟩ := eventually_atTop.mp hbound
  refine ⟨hd,C+D,by linarith,?_⟩
  intro B
  obtain ⟨Y,hY,hw⟩ := hall (max B X)
  refine ⟨Y,(max_le_max_right 2 (le_max_left B X)).trans hY,?_⟩
  intro x hx
  have hx2 := (le_max_right _ (2:ℝ)).trans (hY.trans hx.1)
  have hXx : X≤x := (le_max_right B X).trans ((le_max_left _ _).trans (hY.trans hx.1))
  refine ⟨hs,by linarith,hx2,0,le_rfl,(exp_pos _).le,?_⟩
  intro u hu _
  have hn := hX x hXx u hu
  simpa only [zero_mul,add_zero,add_mul,sub_eq_add_neg] using add_le_add (hw x hx) hn

/-- The arithmetic selector equivalence uses the absolute tail only in the
zero-coefficient direction. No prime is selected anew inside a window. -/
theorem balanced_good_iff_pointwise_window_good {s : ℝ} {d : Nat.Primes} (hs : 0<s)
    (tail : EighthPowerTail (primeError (d:ℕ) 18480)) :
    balancedGood s d ↔ PointwiseWindowGood s d :=
  ⟨pointwise_window_good_of_balanced hs,balanced_of_pointwise_window_good hs tail⟩

/-- Fixed-conductor power estimates yield the balanced-window target for all
exponents at or above 3/8, including the boundary with a prime-dependent constant. -/
theorem countRich_balanced_windows_of_eighth_power
    (tail : ∀ d : Nat.Primes, AllowedPrime d → EighthPowerTail (primeError (d:ℕ) 18480))
    {s : ℝ} (hs : 3/8 ≤ s) : CountRich {d | balancedGood s d} := by
  apply m26_countRich_mono (A:={d | AllowedPrime d}) _ m26_allowed_countRich
  intro d hd
  apply balanced_of_pointwise_window_good (by linarith : 0 < s) (tail d hd)
  obtain ⟨C,hC,hu⟩ := tail d hd
  obtain ⟨X,hX⟩ := eventually_atTop.mp hu
  refine ⟨hd,C,hC,?_⟩
  intro B
  let Y := max (max B 2) X
  refine ⟨Y,le_max_left _ _,?_⟩
  intro x hx
  have hx2 : 2 ≤ x := (le_max_right B 2).trans ((le_max_left _ _).trans hx.1)
  have he : x ^ (-(1/8):ℝ) ≤ x ^ (-1/2+s) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact (le_abs_self _).trans ((hX x ((le_max_right _ X).trans hx.1)).trans
    (mul_le_mul_of_nonneg_left he hC.le))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
