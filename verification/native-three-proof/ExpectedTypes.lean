import Zeta23.RHReference.NativeDirectWindowAdapter
import Zeta23.RHReference.NativeDirectDisplacementAdapter
import Zeta23.RHReference.CompactWindowAdapter
import Zeta23.RHReference.CompactDisplacementAdapter

/-! Independent statement fixtures for the actual source, transfer and terminal seams. -/

set_option autoImplicit false

noncomputable section

open Complex Filter MeasureTheory Set
open Zeta23 Zeta23.EF Zeta23.Poisson
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.OPICATerminal.LiteralRampBound
open Zeta23.OPICARound6.PrimeDeficit
open Zeta23.RHReference Zeta23.RHReference.NativeDirect

example (Y : ℝ) : positiveWindowEnergy literalG Y = literalGEnergy Y :=
  positiveWindowEnergy_literal Y

example {f : ℝ → ℝ} {Y : ℝ} (hY : 2 ≤ Y) :
    0 ≤ positiveWindowEnergy f Y :=
  positive_window_energy_nonneg hY

example {F : ℂ → ℂ} {z r : ℂ} (hm : MeromorphicAt F z)
    (hr : Tendsto (fun w => (w - z) * F w) (𝓝[≠] z) (𝓝 r)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧
      ∀ᶠ w in 𝓝[≠] z, F w = r / (w - z) + h w :=
  local_simple_pole_expansion hm hr

example {b T : ℝ} (hb : 1 / 2 < b) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T :=
  exists_allowed_twistsAvoid hb

example {d : Nat.Primes} {b T : ℝ} (hb : 1 / 2 < b) (hT : 0 ≤ T)
    (havoid : TwistsAvoid d b T) :
    ∀ x : ℝ, b < x → weightedResidue d (x : ℂ) ≠ 0 →
      0 < (weightedResidue d (x : ℂ)).re ∧ (weightedResidue d (x : ℂ)).im = 0 :=
  weightedResidue_positive_real hb hT havoid

example {d : Nat.Primes} {b T : ℝ} {ρ : ℂ} (hz : ρ ∈ zetaZeroConfig.carrier)
    (hb : b ≤ ρ.re) (hT : |ρ.im| ≤ T) (havoid : TwistsAvoid d b T) :
    weightedResidue d ρ ≠ 0 :=
  weightedResidue_ne_zero_at_actual_zero hz hb hT havoid

example (d : Nat.Primes) (hd : AllowedPrime d) {b T : ℝ} (hb : 1 / 2 < b)
    (hT : 0 ≤ T) (havoid : TwistsAvoid d b T) :
    ∃ F : ℂ → ℂ,
      Deduction.PoleData (fun u => Real.exp (-b * u) * weightedRamp d (Real.exp u))
        F (shiftedPoleSet (weightedResidue d) b) :=
  weighted_shifted_poleData d hd hb hT havoid

example {h : ℝ} (hh : 0 < h) (ha : h < 3 * displacement) :
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ weightedEnergy d Y :=
  exists_weighted_energy_growth hh ha

example {d : Nat.Primes} (hd : AllowedPrime d) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1 / 2) :
    ∀ᶠ Y : ℝ in atTop, weightedEnergy d Y ≤ Y ^ (3 * t) / (2 * t) :=
  weightedEnergy_eventual_upper hd ht ht'

example {x : ℝ} (hx : 2 ≤ x) :
    tsupport (exponentialRampTest x) ⊆ Icc (-Real.log x) (Real.log x) :=
  exponentialRampTest_support hx

example {x : ℝ} (hx : 2 ≤ x) (z : ℂ)
    (h₀ : (1 / 2 + I * z : ℂ) ≠ 0) (h₁ : (1 / 2 + I * z : ℂ) ≠ 1) :
    paperFT (exponentialRampTest x) z =
      ((x : ℂ) ^ (1 / 2 + I * z - 1) + (x : ℂ) ^ (-(1 / 2 + I * z)) -
        (1 + (x : ℂ)⁻¹)) / (2 * (1 / 2 + I * z) * (1 / 2 + I * z - 1)) :=
  paperFT_exponentialRampTest hx z h₀ h₁

example {x : ℝ} (hx : 2 ≤ x) :
    paperFT (exponentialRampTest x) (I / 2) +
      paperFT (exponentialRampTest x) (-I / 2) =
        (((1 - x⁻¹) * Real.log x : ℝ) : ℂ) :=
  exponentialRampTest_pole_sum hx

example {x : ℝ} (hx : 2 ≤ x) :
    literalG x / x = 1 + Real.eulerMascheroniConstant - Real.log x / x +
      (archTestIntegral x - zeroTestSum x).re :=
  literalG_div_eq_exponentialEF hx

example {x : ℝ} (hx : 2 ≤ x) :
    ‖zeroTestSum x - zeroTestLimit‖ ≤
      (3 / 2 : ℝ) * zeroRampWeightSum * x ^ (displacement - 1 / 2) :=
  zeroTestSum_sub_limit_le hx

example {x : ℝ} (hx : 2 ≤ x) :
    ‖archTestIntegral x - archTestLimit‖ ≤
      (3 / 2 : ℝ) * muQuadraticMass * x ^ (-(1 / 2 : ℝ)) :=
  archTestIntegral_sub_limit_le hx

example (x : ℝ) : Deduction.Gchi (1 : DirichletCharacter ℂ 1) x = (literalG x : ℂ) :=
  principal_Gchi_eq_literal_complex x

example :
    Tendsto (fun ε : ℝ => ε * ∫ x in Ioi (1 : ℝ), literalG x / x * x ^ (-1 - ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  literal_mellin_abel_tendsto_zero

example : 1 + Real.eulerMascheroniConstant + (archTestLimit - zeroTestLimit).re = 0 :=
  literalRamp_exact_center_cancel

example :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      |literalG x| ≤ K * x ^ (1 / 2 + displacement) :=
  literal_ramp_abs_le_displacement

example {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ Y : ℝ in atTop,
        |literalG Y| ^ 3 ≤ K ^ 3 * Y ^ (3 / 2 + 3 * ε) * (1 + weightedEnergy d Y) :=
  literal_ramp_cube_le_weighted_energy hε

example {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, |literalG x| ≤ x ^ (1 / 2 + t) :=
  native_literal_eventual_abs_upper ht

example (t : ℝ) (ht : 0 < t) (B : ℝ) :
    ∃ Y : ℝ, max B 2 ≤ Y ∧
      ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)), literalG x ≤ x ^ (1 / 2 + t) := by
  obtain ⟨Y, hY, hbound⟩ := native_literal_windows t ht B
  exact ⟨Y, hY, fun x hx => by simpa only [one_mul] using hbound x hx⟩

example (η : ℝ) (hη : 0 < η) (B : ℝ) :
    ∃ Y : ℝ, max B 2 ≤ Y ∧ literalGEnergy Y ≤ Y ^ η :=
  native_literal_energy_subpower η hη B

example {κ C : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ literalGEnergy Y ≤ C * Y ^ κ) :
    displacement ≤ κ / 3 :=
  displacement_le_of_cofinal_energy_upper hκ h

example : RiemannHypothesis := riemannHypothesis_native_direct_windows
example : RiemannHypothesis := riemannHypothesis_native_direct_displacement

example : RiemannHypothesis := riemannHypothesis_compact_literal_ramp_candidate
example : RiemannHypothesis := riemannHypothesis_compact_windows
example : RiemannHypothesis := riemannHypothesis_compact_displacement
