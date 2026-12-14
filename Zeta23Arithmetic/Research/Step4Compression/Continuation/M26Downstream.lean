import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26StrongResidual
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26Population
import Zeta23.Step4Compression.Weighted.S2.Targets
import Zeta23.Step4Compression.Weighted.S1.BadDensity
import Zeta23.Step4Compression.Weighted.S1.ConditionalClosure

/-! Conditional downstream supply. The same prime is fixed before the
asymptotic threshold or complete-window choice. No historical upper used. -/

noncomputable section
open Real Set Filter Finset Parameters
open scoped Topology
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Weighted
open Zeta23.Step4Compression.Weighted.S1
open Zeta23.Step4Compression.Weighted.S2
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Actual allowed-prime parameter conversion, using the new upper as input. -/
theorem m26_allowed_tolerance_of_balanced (selector : SignedSelector)
    (supply : ParameterBalanced) : AllowedToleranceUpper := by
  intro d hd η hη
  have hmod : (d:ℕ)%18480=9239 := by
    have hm : (d:ℕ)≡9239 [MOD 18480] :=
      (ZMod.natCast_eq_natCast_iff (d:ℕ) 9239 18480).1 hd
    simpa [Nat.ModEq] using hm
  let P : Parameters := ⟨18480,d,dvd_refl _,d.2,by constructor <;> omega⟩
  exact m26_parameter_tolerance_of_balanced selector supply P η hη

/-- All sufficiently late first scales imply a complete cofinal window.
One constant C is retained throughout. -/
theorem m26_balanced_good_of_parameter_balanced (supply : ParameterBalanced)
    (d : Nat.Primes) (hd : AllowedPrime d) (s : ℝ) (hs : 0<s) : balancedGood s d := by
  have hmod : (d:ℕ)%18480=9239 := by
    have hm : (d:ℕ)≡9239 [MOD 18480] :=
      (ZMod.natCast_eq_natCast_iff (d:ℕ) 9239 18480).1 hd
    simpa [Nat.ModEq] using hm
  let P : Parameters := ⟨18480,d,dvd_refl _,d.2,by constructor <;> omega⟩
  obtain ⟨C,hC,hbal⟩ := supply P s hs
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp hbal
  refine ⟨hd,C,hC,fun B=>?_⟩
  let Y := max (max B 2) B₀
  refine ⟨Y,le_max_left _ _,fun x hx=>?_⟩
  have hx' := hB₀ x ((le_max_right _ _).trans hx.1)
  exact ⟨hs,hC,hx'.1,by simpa only [P] using hx'.2⟩

theorem m26_balanced_supplier_of_parameter_balanced (supply : ParameterBalanced) :
    independent_slack_or_balanced_supplier_balanced_windows_target := by
  intro s hs
  apply m26_countRich_mono (A:={d | AllowedPrime d}) _ m26_allowed_countRich
  exact fun d hd=>m26_balanced_good_of_parameter_balanced supply d hd s hs

/-- All allowed primes are good at each κ>0 if the tolerance upper is
available. The exact complete-window integral is already retained. -/
theorem m26_good_of_tolerance (upper : AllowedToleranceUpper)
    (d : Nat.Primes) (hd : AllowedPrime d) (κ : ℝ) (hκ : 0<κ) : Good κ d := by
  let s := κ/4
  have hs : 0<s := by dsimp [s]; positivity
  have hup : ∀ᶠ x : ℝ in atTop, primeError (d:ℕ) 18480 x≤x^(s-1/2) := by
    simpa only [show (-1/2+s:ℝ)=s-1/2 by ring] using upper d hd s hs
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp (energy_upper_of_pointwise_premise d hd s hs hup)
  refine ⟨hd,1/(2*s),by positivity,fun B=>?_⟩
  let Y := max (max B 2) B₀
  have hY : max B 2≤Y := le_max_left _ _
  have hY1 : 1≤Y := by linarith [(le_max_right B (2:ℝ)).trans hY]
  refine ⟨Y,hY,?_⟩
  calc
    _ ≤ Y^(3*s)/(2*s) := hB₀ Y (le_max_right _ _)
    _ ≤ Y^κ/(2*s) := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hY1 (by dsimp [s]; linarith)) (by positivity)
    _ = _ := by ring

theorem m26_good_supplier_of_tolerance (upper : AllowedToleranceUpper) :
    countRich_good_supplier_target := by
  intro κ hκ
  apply m26_countRich_mono (A:={d | AllowedPrime d}) _ m26_allowed_countRich
  exact fun d hd=>m26_good_of_tolerance upper d hd κ hκ

theorem m26_null_sequence_of_all_exponents (supply : countRich_good_supplier_target) :
    countRich_good_supplier_null_sequence_target := by
  let κ : ℕ→ℝ := fun i=>1/((i:ℝ)+1)
  have hpos : ∀ i,0<κ i := by intro i; dsimp [κ]; positivity
  exact ⟨κ,hpos,tendsto_one_div_add_atTop_nhds_zero_nat,fun i=>supply (κ i) (hpos i)⟩

theorem m26_selected_cofinal_of_good (supply : countRich_good_supplier_target) :
    selected_prime_cofinal_supplier_target := by
  intro κ b T hκ hb hT
  obtain ⟨d,hd,hAvoid⟩ := countRich_twist_selection {d | Good κ d} b T
    (fun d hd=>hd.1) (supply κ hκ) hb hT
  exact ⟨d,hd.1,hAvoid,hd⟩

/-- Select the actual d before obtaining its own eventual pointwise bound. -/
theorem m26_selected_pointwise_of_tolerance (upper : AllowedToleranceUpper) :
    selected_prime_pointwise_supplier_target := by
  intro β T hβ hβ1 hT
  obtain ⟨d,hd,hAvoid⟩ := countRich_twist_selection {d | AllowedPrime d} β T
    (fun _ hd=>hd) m26_allowed_countRich hβ hT
  have h := upper d hd (β-1/2) (by linarith)
  exact ⟨d,hd,hAvoid,by simpa only [show (-1/2+(β-1/2):ℝ)=β-1 by ring] using h⟩

/-- All five downstream supplier *types*, explicitly conditional on the
same universal twelve-L remainder supply and a signed selector. -/
theorem m26_downstream_of_twelve (selector : SignedSelector) (supply : TwelveRemainderSupply) :
    independent_slack_or_balanced_supplier_balanced_windows_target ∧
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  have bal := m26_parameter_balanced_of_twelve supply
  have up := m26_allowed_tolerance_of_balanced selector bal
  have good := m26_good_supplier_of_tolerance up
  exact ⟨m26_balanced_supplier_of_parameter_balanced bal,good,
    m26_null_sequence_of_all_exponents good,m26_selected_cofinal_of_good good,
    m26_selected_pointwise_of_tolerance up⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
