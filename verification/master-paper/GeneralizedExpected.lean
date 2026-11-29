import Zeta23.OPICATerminal.Analytic.LiteralRampBound.ExponentialAutocorrelation
import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedArithmeticUpper
import Zeta23.OPICATerminal.Analytic.Weighted.RegionalDisplacement
import Zeta23.OPICATerminal.Analytic.Weighted.WeightedEnergyInvariant
import Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergySharpness
import Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
import Zeta23.RHReference.NativeDirect.GeneralizedWindowSupply

/-! Independent exact types for the generalized results used in the manuscripts. -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

open Zeta23 Zeta23.EF
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.OPICATerminal.LiteralRampBound
open Zeta23.OPICARound6.PrimeDeficit
open Zeta23.RHReference.NativeDirect

-- XXXIV.2. The two moment regimes and the original quadratic specialization.
theorem check_generalPositiveWindowEnergy_quadratic : ∀ (f : ℝ → ℝ) {Y : ℝ}, 0 < Y →
    generalPositiveWindowEnergy f 2 (3 / 2) Y = positiveWindowEnergy f Y :=
  @generalPositiveWindowEnergy_quadratic

theorem check_general_positive_energy_window_one : ∀ {f : ℝ → ℝ} {Y c L θ : ℝ}, 2 ≤ Y → 1 ≤ c → c ≤ L → 1 / 2 < θ →
    ContinuousOn f (Icc Y (Y ^ L)) →
    (∫ x in Icc (Y ^ c) (Y ^ L), max (f x) 0 * x ^ (-θ - 1)) ≤
      generalPositiveWindowEnergy f 1 L Y * (Y ^ c) ^ (-(θ - 1 / 2)) :=
  @general_positive_energy_window_one

theorem check_general_positive_energy_window_holder : ∀ {f : ℝ → ℝ} {Y p q c L θ : ℝ}, 2 ≤ Y → p.HolderConjugate q →
    1 ≤ c → c ≤ L → 1 / 2 < θ → ContinuousOn f (Icc Y (Y ^ L)) →
    (∫ x in Icc (Y ^ c) (Y ^ L), max (f x) 0 * x ^ (-θ - 1)) ≤
      (generalPositiveWindowEnergy f p L Y) ^ (1 / p) *
        (Y ^ c) ^ (-(θ - 1 / 2)) / (q * (θ - 1 / 2)) ^ (1 / q) :=
  @general_positive_energy_window_holder

-- XXXIV.3–4. Choice of prime precedes the quantified energy parameters.
theorem check_exists_fixed_twist_general_weighted_energy_growth_of_right_zero : ∀ {ρ : ℂ}, ρ ∈ zetaZeroConfig.carrier → 1 / 2 < ρ.re →
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ {p L h : ℝ}, 1 ≤ p → 1 < L → 0 < h → h < p * L * (ρ.re - 1 / 2) →
        ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ generalWeightedEnergy d p L Y :=
  @exists_fixed_twist_general_weighted_energy_growth_of_right_zero

theorem check_exists_general_weighted_energy_growth : ∀ {p L h : ℝ}, 1 ≤ p → 1 < L → 0 < h → h < p * L * displacement →
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ generalWeightedEnergy d p L Y :=
  @exists_general_weighted_energy_growth

-- XXXIV.5–6. The upper windows and coefficients can differ by prime.
theorem check_displacement_le_of_all_cofinal_general_weighted_upper : ∀ {p L κ : ℝ}, 1 ≤ p → 1 < L → 0 ≤ κ →
    (∀ d : Nat.Primes, AllowedPrime d → ∃ C : ℝ, ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ generalWeightedEnergy d p L Y ≤ C * Y ^ κ) →
    displacement ≤ κ / (p * L) :=
  @displacement_le_of_all_cofinal_general_weighted_upper

theorem check_regional_abs_re_sub_half_le_of_cofinal_general_weighted_upper : ∀ {d : Nat.Primes} {b T p L κ : ℝ}, AllowedPrime d → 1 / 2 < b →
    0 ≤ T → TwistsAvoid d b T → 1 ≤ p → 1 < L → 0 ≤ κ →
    (∃ C : ℝ, ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      generalWeightedEnergy d p L Y ≤ C * Y ^ κ) →
    ∀ ρ ∈ zetaZeroConfig.carrier, |ρ.im| ≤ T →
      |ρ.re - 1 / 2| ≤ max (b - 1 / 2) (κ / (p * L)) :=
  @regional_abs_re_sub_half_le_of_cofinal_general_weighted_upper

theorem check_exists_one_allowed_prime_growth_on_finite_zero_population : ∀ (zeros : Finset ℂ), zeros.Nonempty →
    (∀ ρ ∈ zeros, ρ ∈ zetaZeroConfig.carrier ∧ 1 / 2 < ρ.re) →
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ ρ ∈ zeros, ∀ {p L h : ℝ}, 1 ≤ p → 1 < L → 0 < h →
        h < p * L * (ρ.re - 1 / 2) → ∀ᶠ Y : ℝ in atTop,
          Y ^ h ≤ generalWeightedEnergy d p L Y :=
  @exists_one_allowed_prime_growth_on_finite_zero_population

theorem check_displacement_eq_zero_of_general_weighted_upper_sequence : ∀ {p L : ℝ} {κ : ℕ → ℝ}, 1 ≤ p → 1 < L → (∀ n, 0 ≤ κ n) →
    Tendsto κ atTop (𝓝 0) →
    (∀ n d, AllowedPrime d → CofinalGeneralWeightedUpper d p L (κ n)) →
    displacement = 0 :=
  @displacement_eq_zero_of_general_weighted_upper_sequence

theorem check_generalWeightedEnergy_eventual_upper : ∀ {d : Nat.Primes}, AllowedPrime d → ∀ {p L t : ℝ},
    0 < p → 1 ≤ L → 0 < t → t < 1 / 2 →
    ∀ᶠ Y : ℝ in atTop, generalWeightedEnergy d p L Y ≤ Y ^ (p * L * t) / (p * t) :=
  @generalWeightedEnergy_eventual_upper

-- XXXV.1. The real overlap integral equals the original complex-valued test.
theorem check_exponentialRampTest_eq_half_autocorrelation : ∀ {x : ℝ}, 2 ≤ x → ∀ u : ℝ,
    exponentialRampTest x u = (((∫ t : ℝ,
      truncatedRampExponential x t * truncatedRampExponential x (t - u)) / 2 : ℝ) : ℂ) :=
  @exponentialRampTest_eq_half_autocorrelation

-- XXXV.6. The same prime and the same tail work at every scale in the window.
theorem check_exists_eventually_literal_rate_transfer : ∀ {p L ε : ℝ}, 1 ≤ p → 1 < L → 0 < ε →
    ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
        |literalG (Y ^ u)| / Y ^ (u / 2) ≤
          K * Y ^ (u * ε) * (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)) :=
  @exists_eventually_literal_rate_transfer

-- XXXV.7. One cofinal witness meets the lower bound's eventual onset.
theorem check_cofinal_abs_upper_windows_of_rate_transfer : ∀ {F E : ℝ → ℝ} {K b r ε κ C U t : ℝ},
    0 < r → 1 ≤ U → 0 ≤ K → 0 ≤ C → 0 ≤ κ → ε + κ / r < t →
    (∀ Y, 2 ≤ Y → 0 ≤ E Y) →
    (∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
      |F (Y ^ u)| ≤ K * Y ^ (u * (b + ε)) * (1 + E Y) ^ (u / r)) →
    (∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ E Y ≤ C * Y ^ κ) →
    ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ ∀ x ∈ Icc Y (Y ^ U), |F x| ≤ x ^ (b + t) :=
  @cofinal_abs_upper_windows_of_rate_transfer

theorem check_generalWeightedEnergy_two_three_halves : ∀ (d : Nat.Primes) (Y : ℝ),
    2 ≤ Y → generalWeightedEnergy d 2 (3 / 2) Y = weightedEnergy d Y :=
  @generalWeightedEnergy_two_three_halves

-- XXXV.5. The left-end power inequality and the exact legacy cubic.
theorem check_exists_eventually_literal_power_le_weighted_energy :
    ∀ {p L ε : ℝ}, 1 ≤ p → 1 < L → 0 < ε →
      ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
        ∀ᶠ Y : ℝ in atTop, |literalG Y| ^ (p * L) ≤
          K ^ (p * L) * Y ^ ((p * L) * (1 / 2 + ε)) * (1 + generalWeightedEnergy d p L Y) :=
  @exists_eventually_literal_power_le_weighted_energy

theorem check_literal_ramp_cube_le_weighted_energy_via_general_rate_transfer :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
        ∀ᶠ Y : ℝ in atTop,
          |literalG Y| ^ 3 ≤ K ^ 3 * Y ^ (3 / 2 + 3 * ε) * (1 + weightedEnergy d Y) :=
  @literal_ramp_cube_le_weighted_energy_via_general_rate_transfer

theorem check_literal_abs_upper_on_weighted_power_window_of_rate_transfer :
    ∀ {d : Nat.Primes} {p L ε Y K C κ : ℝ},
      1 ≤ p → 1 < L → 2 ≤ Y → 0 ≤ K → 0 ≤ C → 0 ≤ κ →
      (∀ u : ℝ, 1 ≤ u →
        |literalG (Y ^ u)| ≤ K * Y ^ (u * (1 / 2 + ε)) *
          (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L))) →
      generalWeightedEnergy d p L Y ≤ C * Y ^ κ →
      ∀ x ∈ Icc Y (Y ^ L), |literalG x| ≤ K * (1 + C) ^ (1 / p) * x ^ (1 / 2 + ε + κ / (p * L)) :=
  @literal_abs_upper_on_weighted_power_window_of_rate_transfer

theorem check_cofinal_literal_abs_upper_windows_of_weighted_rate_transfer :
    ∀ {d : Nat.Primes} {p L ε K C κ U t : ℝ},
      1 ≤ p → 1 < L → 1 ≤ U → 0 ≤ K → 0 ≤ C → 0 ≤ κ → ε + κ / (p * L) < t →
      (∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
        |literalG (Y ^ u)| ≤ K * Y ^ (u * (1 / 2 + ε)) *
          (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L))) →
      (∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ generalWeightedEnergy d p L Y ≤ C * Y ^ κ) →
      ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ ∀ x ∈ Icc Y (Y ^ U), |literalG x| ≤ x ^ (1 / 2 + t) :=
  @cofinal_literal_abs_upper_windows_of_weighted_rate_transfer

theorem check_generalizedNativeLiteralWindows :
    ∀ {p L : ℝ}, 1 ≤ p → 1 < L → ∀ t : ℝ, 0 < t → ∀ B : ℝ,
      ∃ Y : ℝ, max B 2 ≤ Y ∧
        ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)), literalG x ≤ 1 * x ^ (1 / 2 + t) :=
  @generalizedNativeLiteralWindows

theorem check_coe_displacement_mul_le_weightedEnergyGrowthInvariant :
    ∀ {p L : ℝ}, 1 ≤ p → 1 < L →
      ((p * L * displacement : ℝ) : EReal) ≤ weightedEnergyGrowthInvariant p L :=
  @coe_displacement_mul_le_weightedEnergyGrowthInvariant

theorem check_generalPositiveWindowEnergy_power_model :
    ∀ {p L a Y : ℝ}, 0 < p → 1 ≤ L → 0 < a → 1 ≤ Y →
      generalPositiveWindowEnergy (fun x => x ^ (1 / 2 + a)) p L Y =
        (Y ^ (p * L * a) - Y ^ (p * a)) / (p * a) :=
  @generalPositiveWindowEnergy_power_model

theorem check_eventual_general_weighted_energy_growth_of_right_zero :
    ∀ {d : Nat.Primes}, AllowedPrime d → ∀ {b p L h : ℝ} {ρ : ℂ},
      1 / 2 < b → b < ρ.re → ρ ∈ zetaZeroConfig.carrier → TwistsAvoid d b |ρ.im| →
      1 ≤ p → 1 < L → 0 < h → h < p * L * (ρ.re - 1 / 2) →
      ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ generalWeightedEnergy d p L Y :=
  @eventual_general_weighted_energy_growth_of_right_zero

theorem check_general_positive_energy_le_of_pointwise_upper :
    ∀ {f : ℝ → ℝ} {p L t Y : ℝ}, 0 < p → 1 ≤ L → 0 < t → 2 ≤ Y →
      ContinuousOn f (Icc Y (Y ^ L)) → (∀ x ∈ Icc Y (Y ^ L), f x ≤ x ^ (1 / 2 + t)) →
      generalPositiveWindowEnergy f p L Y ≤ Y ^ (p * L * t) / (p * t) :=
  @general_positive_energy_le_of_pointwise_upper

theorem check_eventually_displacement_power_bound :
    ∀ {ι : Type*} {Allowed : ι → Prop} {E : ι → ℝ → ℝ} {a r ε : ℝ},
      0 < r → 0 < ε → (∃ d, Allowed d) → (∀ d, Allowed d → ∀ Y, 2 ≤ Y → 0 ≤ E d Y) →
      (∀ {h : ℝ}, 0 < h → h < r * a →
        ∃ d, Allowed d ∧ ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ E d Y) →
      ∃ d, Allowed d ∧ ∀ᶠ Y : ℝ in atTop, Y ^ a ≤ Y ^ ε * (1 + E d Y) ^ (1 / r) :=
  @eventually_displacement_power_bound

theorem check_exists_fixed_twist_eventually_literal_rate_transfer :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
        ∀ {p L : ℝ}, 1 ≤ p → 1 < L →
          ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
            |literalG (Y ^ u)| / Y ^ (u / 2) ≤
              K * Y ^ (u * ε) * (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)) :=
  @exists_fixed_twist_eventually_literal_rate_transfer

-- The literal envelope supplies one amplitude before any observation geometry.
theorem check_exists_uniform_literal_rate_transfer_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p L ε : ℝ}, 1 ≤ p → 1 < L → 0 < ε →
      ∃ d : Nat.Primes, AllowedPrime d ∧
        ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
          |literalG (Y ^ u)| ≤ K * Y ^ (u * (1 / 2 + ε)) *
            (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)) :=
  @exists_uniform_literal_rate_transfer_constant

-- The generalized subwindow estimate supplies the original shifted Landau contract.
theorem check_shifted_windowHypU_of_cofinal_general_energy :
    ∀ {f : ℝ → ℝ} {b p L c θ h : ℝ},
      (∀ u v : ℝ, 0 < u → ContinuousOn f (Icc u v)) →
      1 ≤ p → 1 < c → c < L → 1 / 2 < θ → h < p * c * (θ - 1 / 2) →
      (∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ generalPositiveWindowEnergy f p L Y ≤ Y ^ h) →
      Deduction.WindowHypU (fun u => Real.exp (-b * u) * f (Real.exp u)) (θ - b) (L / c - 1) :=
  @shifted_windowHypU_of_cofinal_general_energy
