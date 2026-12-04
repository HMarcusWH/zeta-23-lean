import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRates
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50ScalarCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorAdapters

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
