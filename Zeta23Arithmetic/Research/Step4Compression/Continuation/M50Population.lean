import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelector
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26Downstream

/-! Provenance-preserving receiving implications. The two selector-free
supplier targets and the four selector-dependent population targets remain
separate. No assertion of independent underlying arithmetic supply. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Weighted.S1
open Zeta23.Step4Compression.Weighted.S2
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The frozen balanced-window target requires no analytic selector. -/
theorem m50_parameter_balanced (supply : M50TaggedSupply) : ParameterBalanced := by
  intro P s hs
  let ε : ℝ := min (s/12) (1/200)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε1 : ε<1/100 := by dsimp [ε]; linarith [min_le_right (s/12) (1/200:ℝ)]
  have hgap : (5 : ℝ) * ε ≤ s := by
    dsimp [ε]
    linarith [min_le_left (s / 12) (1 / 200 : ℝ)]
  let C : ℝ := (23/2:ℝ)*(P.N₀.totient:ℝ)
  have hC : 0<C := by
    have h := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne P.N₀))
    dsimp [C]; exact mul_pos (by norm_num) (by exact_mod_cast h)
  refine ⟨C,hC,?_⟩
  filter_upwards [m50_wide_rates supply P ε hε hε1] with x hx
  obtain ⟨hx2,hsq,A,ha0,ha1,hae,hall⟩ := hx
  have hscale : (1e6 : ℝ) = (10 : ℝ) ^ 6 := by norm_num
  simp only [hscale] at hsq hae hall
  refine ⟨hx2,A,ha0,hae,fun u hu₁ hu₂=>?_⟩
  exact (hall u ⟨hu₁,hu₂.trans hsq⟩).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hgap])) hC.le)

/-- Source-specific tolerance, not a generic selector or an RH terminal. -/
theorem m50_allowed_tolerance (supply : M50TaggedSupply) (schedule : M50SelectorSchedule) :
    AllowedToleranceUpper := by
  intro d hd η hη
  have hmod : (d:ℕ)%18480=9239 := by
    have hm : (d:ℕ)≡9239 [MOD 18480] :=
      (ZMod.natCast_eq_natCast_iff (d:ℕ) 9239 18480).1 hd
    simpa [Nat.ModEq] using hm
  let P : Parameters := ⟨18480,d,dvd_refl _,d.2,by constructor <;> omega⟩
  exact m50_parameter_tolerance supply schedule P η hη

theorem m50_selector_free_targets (supply : M50TaggedSupply) :
    independent_slack_or_balanced_supplier_relaxed_power_target ∧
    independent_slack_or_balanced_supplier_balanced_windows_target :=
  ⟨m50_relaxed_zero_of_tagged supply,
    m26_balanced_supplier_of_parameter_balanced (m50_parameter_balanced supply)⟩

theorem m50_population_targets (upper : AllowedToleranceUpper) :
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  have good := m26_good_supplier_of_tolerance upper
  exact ⟨good,m26_null_sequence_of_all_exponents good,m26_selected_cofinal_of_good good,
    m26_selected_pointwise_of_tolerance upper⟩

theorem m50_six_of_tagged (supply : M50TaggedSupply) (schedule : M50SelectorSchedule) :
    independent_slack_or_balanced_supplier_relaxed_power_target ∧
    independent_slack_or_balanced_supplier_balanced_windows_target ∧
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  have hs := m50_selector_free_targets supply
  exact ⟨hs.1,hs.2,m50_population_targets (m50_allowed_tolerance supply schedule)⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
