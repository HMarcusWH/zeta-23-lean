import Zeta23Arithmetic.Research.Step4Compression.S34Slack.BalancedResidual
import Zeta23.Step4Compression.Weighted.CompleteWindow
import Zeta23.Step4Compression.Weighted.S1.SelectedPrimeConfinement
import Zeta23Arithmetic.New.Endgame.OneSidedCriterion
import Zeta23.Step4Compression.Analytic.GWIN.GammaWindow
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

noncomputable section
open Set Filter Real
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Weighted
open Zeta23.Step4Compression.Weighted.S1
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

theorem eventual_upper_of_strict_exponent_slack (R : ℝ→ℝ) (C ε σ η : ℝ)
    (_hC : 0≤C) (hε : 0<ε) (_hε1 : ε<1/100) (hσ : 0≤σ) (hη : 0<η)
    (hgap : 6*ε+σ<η)
    (hu : ∀ᶠ x : ℝ in atTop, R x≤C*x^(-1/2+6*ε+σ)+x^(-10^6:ℝ)) :
    ∀ᶠ x : ℝ in atTop, R x≤x^(-1/2+η) := by
  let a : ℝ := -1/2+6*ε+σ
  let b : ℝ := -1/2+η
  obtain ⟨B,hB⟩ := eventual_strict_power_gap b a (C+1) (by dsimp [a,b]; linarith)
  filter_upwards [hu,eventually_ge_atTop B,eventually_ge_atTop (1:ℝ)] with x hx hxB hx1
  have he : (-10^6:ℝ)≤a := by dsimp [a]; norm_num; linarith
  calc
    R x ≤ C*x^a+x^(-10^6:ℝ) := hx
    _ ≤ C*x^a+x^a := add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hx1 he)
    _ = (C+1)*x^a := by ring
    _ ≤ x^b := (hB x hxB).le

theorem cofinal_weighted_energy_of_balanced_windows (d : Nat.Primes) (s C : ℝ)
    (hd : AllowedPrime d) (hs : 0<s) (hC : 0<C)
    (hwin : ∀ᶠ t : ℝ in atTop, ∀ A∈Icc 0 t.exp,
      ∃ u∈Icc t (t^2), primeError (d:ℕ) 18480 u.exp-A*primeError (d:ℕ) 1 u.exp≤(-t).exp)
    (hu : ∀ B : ℝ, ∃ Y : ℝ, max B 2≤Y ∧ ∀ x∈Icc Y (Y^(3/2:ℝ)), balanced_residual d 18480 s C x) :
    ∀ B : ℝ, ∃ Y : ℝ, max B 2≤Y ∧ weightedEnergy d Y≤(C+1)^2/(2*s)*Y^(3*s) := by
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp (pointwise_upper_of_balanced_residual d 18480 s C hwin)
  intro B
  obtain ⟨Y,hY,hbal⟩ := hu (max B B₀)
  have hY2 : 2≤Y := (le_max_right _ _).trans hY
  have hlate : max B B₀≤Y := (le_max_left _ _).trans hY
  have hpoint : ∀ x∈Icc Y (Y^(3/2:ℝ)), primeError (d:ℕ) 18480 x≤(C+1)*x^(s-1/2) := by
    intro x hx
    have hh := hB₀ x ((le_max_right _ _).trans (hlate.trans hx.1)) (hbal x hx)
    convert hh using 1 <;> ring
  have henergy := energy_upper_of_pointwise_premise_complete_window d hd Y s (C+1)
    hY2 hs (by linarith) hpoint
  exact ⟨Y,max_le ((le_max_left _ _).trans hlate) hY2,henergy.1.trans henergy.2⟩

/-- Historical signed selector is a retained analytic dependency only.
This receiver does not prove a balanced-window supplier. -/
theorem rh_of_countRich_balanced_windows_of_selector
    (selector : Zeta23Arithmetic.Research.Step4Compression.Common.SignedSelector)
    (hs : independent_slack_or_balanced_supplier_balanced_windows_target) :
    RiemannHypothesis := by
  apply rh_of_countRich_supplier
  intro κ hκ
  let s : ℝ := κ/4
  have hs0 : 0<s := by dsimp [s]; positivity
  have hsub : {d | balancedGood s d} ⊆ {d | Good κ d} := by
    intro d hd
    obtain ⟨hd,C,hC,hu⟩ := hd
    obtain ⟨hmod,hcop⟩ := allowed_prime_facts hd
    have hwin := selector _ _ _ _ (isPolar_primeError hmod hcop)
      (isPolar_primeError hmod (Nat.coprime_one_left _))
    have hE := cofinal_weighted_energy_of_balanced_windows d s C hd hs0 hC hwin hu
    refine ⟨hd,(C+1)^2/(2*s),by positivity,fun B => ?_⟩
    obtain ⟨Y,hY,hEY⟩ := hE B
    refine ⟨Y,hY,hEY.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [(le_max_right B (2:ℝ)).trans hY])
        (by dsimp [s]; linarith)) (by positivity)
  intro ε he he1 B
  obtain ⟨X,hX,hcount⟩ := hs s hs0 ε he he1 B
  have hmono : (primeCountBelow {d | balancedGood s d} X:ℝ)≤primeCountBelow {d | Good κ d} X := by
    exact_mod_cast primeCountBelow_mono hsub X
  exact ⟨X,hX,hcount.trans hmono⟩

theorem rh_of_countRich_balanced_windows_retained_window
    (hs : independent_slack_or_balanced_supplier_balanced_windows_target) :
    RiemannHypothesis :=
  rh_of_countRich_balanced_windows_of_selector
    (fun E E' r r' h h' => h.exists_window_sub_mul_le h') hs

/-- Identical balanced-window supplier, but use the new signed Gamma proof. -/
theorem rh_of_countRich_balanced_windows
    (hs : independent_slack_or_balanced_supplier_balanced_windows_target) :
    RiemannHypothesis :=
  rh_of_countRich_balanced_windows_of_selector
    Zeta23.Step4Compression.Analytic.GWIN.exists_window_sub_mul_le_gamma hs

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
