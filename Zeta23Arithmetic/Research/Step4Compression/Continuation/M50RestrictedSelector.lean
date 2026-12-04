import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRates
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50ScalarCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorData

/-! Proposed analytic interfaces, not the frozen generic SignedSelector.
The smaller coefficient range and weaker tail are sufficient for the actual
source; a proof of either restricted interface is still required. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The historical generic selector implies the restricted one; not conversely. -/
theorem m50_restricted_of_signed (selector : SignedSelector) : M50RestrictedSelector := by
  intro P
  refine ⟨1,by norm_num,?_⟩
  have hwin := selector _ _ _ _
    (isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d 0).coprime_mul_right)
    (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left)
  filter_upwards [hwin,eventually_ge_atTop (0:ℝ)] with T hT h0
  intro A hA
  obtain ⟨u,hu,hw⟩ := hT A (by simpa only [one_mul] using hA)
  refine ⟨u,hu,hw.trans (Real.exp_le_exp.mpr ?_)⟩
  linarith only [h0]

/-- A restricted quadratic selector lands inside the actual wide window. -/
theorem m50_selector_at_of_restricted (P : Parameters) (ε α : ℝ)
    (hε : 0<ε) (hε1 : ε<1/100) (hεα : ε≤1e6*α)
    (hsel : ∀ᶠ T : ℝ in atTop, ∀ A ∈ Icc 0 (exp (α*T)),
      ∃ u ∈ Icc T (T^2),
        primeError P.d P.N₀ (exp u)-A*primeError P.d 1 (exp u)≤exp (-T/(2*1e6))) :
    M50SelectorAt P ε := by
  have hT : Tendsto (fun x : ℝ=>(1e6:ℝ)*log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [m50_wide_first_scale_exists P ε hε hε1,
    hT.eventually hsel,eventually_ge_atTop (2:ℝ)] with x hx hW hx2
  obtain ⟨D,hDx,hb,hU,hsq,hthick,ht,hA,hAe,hwin⟩ := hx
  have hX : log x=D.logX := by rw [← hDx]; exact Real.log_exp _
  have hsq' : (1e6*log x)^2≤x^(ε/6) := by simpa only [hX,← hU] using hsq
  have hx0 : 0<x := by linarith
  have hcoeff := m50_coefficient_envelope x ε α (by linarith) hεα
  intro A ha
  obtain ⟨u,hu,hw⟩ := hW A ⟨ha.1,ha.2.trans hcoeff⟩
  have htail := m50_square_root_tail x hx0
  exact ⟨u,⟨hu.1,hu.2.trans hsq'⟩,by simpa only [htail] using hw⟩

/-- Choose ε once, with enough slack for both the arithmetic rate and α. -/
theorem m50_schedule_of_restricted (selector : M50RestrictedSelector) : M50SelectorSchedule := by
  intro P η hη
  obtain ⟨α,hα,hsel⟩ := selector P
  obtain ⟨ε,hε,hε1,hgap,hεα⟩ := m50_choose_epsilon η α hη hα
  exact ⟨ε,hε,hε1,by linarith,m50_selector_at_of_restricted P ε α hε hε1 hεα hsel⟩

/-- The wide-window alternative is itself sufficient if available on the
same fixed admissible ε. This is not a new unconditional selector proof. -/
theorem m50_schedule_of_all_wide
    (selector : ∀ (P : Parameters) (ε : ℝ), 0<ε → ε<1/100 → M50SelectorAt P ε) :
    M50SelectorSchedule := by
  intro P η hη
  let ε : ℝ := min (η/12) (1/200)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε1 : ε<1/100 := by dsimp [ε]; linarith [min_le_right (η/12) (1/200:ℝ)]
  have hgap : 5*ε<η := by dsimp [ε]; linarith [min_le_left (η/12) (1/200:ℝ)]
  exact ⟨ε,hε,hε1,hgap,selector P ε hε hε1⟩

/-- At fixed ε, use precisely the A chosen by the first-scale receipt. -/
theorem m50_upper_at_epsilon (supply : M50TaggedSupply) (P : Parameters) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε<1/100) (selector : M50SelectorAt P ε) :
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤
      ((23/2:ℝ)*(P.N₀.totient:ℝ))*x^(-1/2+5*ε)+x^(-1/2:ℝ) := by
  filter_upwards [m50_wide_rates supply P ε hε hε1,selector] with x hx hw
  obtain ⟨hx2,hsq,A,ha0,ha1,hae,hall⟩ := hx
  obtain ⟨u,hu,hsel⟩ := hw A ⟨ha0,ha1⟩
  have hres := hall u hu
  linarith only [hsel,hres]

theorem m50_parameter_tolerance (supply : M50TaggedSupply) (schedule : M50SelectorSchedule)
    (P : Parameters) (η : ℝ) (hη : 0<η) :
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤x^(-1/2+η) := by
  obtain ⟨ε,hε,hε1,hgap,hsel⟩ := schedule P η hη
  let C : ℝ := (23/2:ℝ)*(P.N₀.totient:ℝ)
  obtain ⟨B,hB⟩ := eventual_strict_power_gap (-1/2+η) (-1/2+5*ε) (C+1) (by linarith)
  filter_upwards [m50_upper_at_epsilon supply P ε hε hε1 hsel,
    eventually_ge_atTop B,eventually_ge_atTop (2:ℝ)] with x hx hxB hx2
  have htail : x^(-1/2:ℝ)≤x^(-1/2+5*ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpoint : primeError P.d P.N₀ x≤(C+1)*x^(-1/2+5*ε) := by
    change primeError P.d P.N₀ x≤C*x^(-1/2+5*ε)+x^(-1/2:ℝ) at hx
    nlinarith only [hx,htail]
  exact hpoint.trans (hB x hxB).le

end Zeta23Arithmetic.Research.Step4Compression.Continuation
