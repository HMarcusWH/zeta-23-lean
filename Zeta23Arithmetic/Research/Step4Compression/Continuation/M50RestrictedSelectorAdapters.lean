import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50WideRebase
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50ScalarCore
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions
import Zeta23Arithmetic.New.Endgame.PrimeError

/-! Actual M50 selector adapters used before a tagged arithmetic receipt is chosen. -/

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

end Zeta23Arithmetic.Research.Step4Compression.Continuation
