import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ParitySums
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Repair
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.CoefficientBounds
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Residual
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.GramAlgebra

/- Independent consumers from the frozen A01--A04 contracts. The cap statement
   and Gram statements were separately announced before their proof bodies.
   No continuous integral mean or full Gram conditioning is asserted here. -/
noncomputable section
open scoped BigOperators
open Zeta23.Step4Compression.Native.ExactPrefixEnergy
namespace Round8AnalyticExpected

example (N : ℕ) : mertens N = ∑ d ∈ Finset.Ioc 0 N, (ArithmeticFunction.moebius d : ℝ) := rfl
example (N : ℕ) : reciprocalMertens N =
  ∑ d ∈ Finset.Ioc 0 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := rfl
example (N : ℕ) : oddReciprocalMertens N =
  ∑ d ∈ Finset.Ioc 0 N with Odd d, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := rfl
example (J : ℕ) (o e x : ℝ) : residual J o e x =
  1 - ∑ d ∈ sourceSupport J, repairedWeight J o e d * (Int.floor (x / (d : ℝ)) : ℝ) := rfl
example (J : ℕ) : commonPeriod J = (2 * J).factorial := rfl

def E_raw_total : Prop := ∀ (J : ℕ) (o e : ℝ),
  rawTotal J o e = (1 - e) * mertens J + o * mertens (2 * J)
example : E_raw_total := rawTotal_eq_parity_formula
def E_raw_moment : Prop := ∀ (J : ℕ) (o e : ℝ), rawMoment J o e =
  (1 - e) * reciprocalMertens J + o * reciprocalMertens (2 * J) +
    (e - o) * oddReciprocalMertens J / 2
example : E_raw_moment := rawMoment_eq_parity_formula

def E_gap : Prop := ∀ (J : ℕ), 0 < J → Even J → (1 / 12 : ℝ) ≤ repairGap ℝ J
example : E_gap := one_twelfth_le_repairGap
def E_mass : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  (∑ d ∈ sourceSupport J, repairedWeight J o e d) = -2
example : E_mass := repaired_sum_eq_neg_two
def E_moment : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  (∑ d ∈ sourceSupport J, repairedWeight J o e d / (d : ℝ)) = 0
example : E_moment := repaired_moment_eq_zero
def E_unique : Prop := ∀ (J : ℕ) (o e a b : ℝ), 0 < J → Even J →
  rawTotal J o e + ((J / 2 : ℕ) : ℝ) * a + ((J / 2 : ℕ) : ℝ) * b = -2 →
  rawMoment J o e + harmonicFirst ℝ J * a + harmonicSecond ℝ J * b = 0 →
  a = repairFirst J o e ∧ b = repairSecond J o e
example : E_unique := repair_constants_unique

-- The repaired prefix is unchanged, so this stronger prefix statement needs
-- neither the parity nor positivity hypotheses used for the repair equations.
def E_prefix : Prop := ∀ (J : ℕ) (o e x : ℝ), 1 ≤ x → x < (J : ℝ) + 1 →
  residual J o e x = 0
example : E_prefix := residual_prefix
def E_fract : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J → ∀ (x : ℝ),
  residual J o e x = 1 + ∑ d ∈ sourceSupport J,
    repairedWeight J o e d * Int.fract (x / (d : ℝ))
example : E_fract := residual_eq_fract
def E_bounded : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J → ∀ (x : ℝ),
  |residual J o e x| ≤ 1 + ∑ d ∈ sourceSupport J, |repairedWeight J o e d|
example : E_bounded := residual_abs_le
def E_period_positive : Prop := ∀ (J : ℕ), 0 < commonPeriod J
example : E_period_positive := commonPeriod_pos
def E_periodic : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  Function.Periodic (residual J o e) (commonPeriod J : ℝ)
example : E_periodic := residual_periodic
def E_integer_mean : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  (∑ k ∈ Finset.range (commonPeriod J), residual J o e (k : ℝ)) = 0
example : E_integer_mean := residual_integer_mean_zero

def E_unit_cell : Prop := ∀ (J : ℕ) (o e : ℝ) (k : ℕ) (x : ℝ),
  (k : ℝ) ≤ x → x < (k : ℝ) + 1 → residual J o e x = residual J o e (k : ℝ)
example : E_unit_cell := residual_unit_cell

def E_coordinate_identity : Prop := ∀ (β u v : ℝ),
  4 * (β ^ 2 + u ^ 2 + v ^ 2) - ((β - u - v) ^ 2 + u ^ 2 + v ^ 2) =
    β ^ 2 + (β + u) ^ 2 + (β + v) ^ 2 + (u - v) ^ 2
example : E_coordinate_identity := coordinate_sos_identity
def E_coordinate_norm : Prop := ∀ (β u v : ℝ),
  (β - u - v) ^ 2 + u ^ 2 + v ^ 2 ≤ 4 * (β ^ 2 + u ^ 2 + v ^ 2)
example : E_coordinate_norm := coordinate_norm_bound
def E_conditioning_receiver : Prop := ∀ (J a β u v : ℝ), 0 ≤ J →
  J / 12288 * (u ^ 2 + v ^ 2) ≤ a → 3 * J / 1024 * β ^ 2 ≤ a →
  J / 98304 * ((β - u - v) ^ 2 + u ^ 2 + v ^ 2) ≤ a
example : E_conditioning_receiver := conditioning_lower_of_overlapping_bounds

example (o e : ℝ) : coefficientCap o e =
  max 1 (max |o| |e| + 12 * (|1 - e| + |o| + |o - e|) + 4 * (2 + |o| + |e|)) := rfl
def E_coefficient_cap : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J → ∀ (d : ℕ),
  |repairedWeight J o e d| ≤ coefficientCap o e
example : E_coefficient_cap := repairedWeight_abs_le_cap
def E_basis00 : Prop := ∀ (J : ℕ), 0 < J → Even J → ∀ (d : ℕ),
  |repairedWeight J (0 : ℝ) 0 d| ≤ (49 : ℝ)
example : E_basis00 := basis00_coefficient_cap
def E_basis10 : Prop := ∀ (J : ℕ), 0 < J → Even J → ∀ (d : ℕ),
  |repairedWeight J (1 : ℝ) 0 d| ≤ (49 : ℝ)
example : E_basis10 := basis10_coefficient_cap
def E_basis01 : Prop := ∀ (J : ℕ), 0 < J → Even J → ∀ (d : ℕ),
  |repairedWeight J (0 : ℝ) 1 d| ≤ (49 : ℝ)
example : E_basis01 := basis01_coefficient_cap

#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawTotal_eq_parity_formula
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.rawMoment_eq_parity_formula
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.one_twelfth_le_repairGap
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.repaired_sum_eq_neg_two
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.repaired_moment_eq_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.repair_constants_unique
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_prefix
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_eq_fract
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_abs_le
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.commonPeriod_pos
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_periodic
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_integer_mean_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_unit_cell
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.coordinate_sos_identity
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.coordinate_norm_bound
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.conditioning_lower_of_overlapping_bounds
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.repairedWeight_abs_le_cap
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.basis00_coefficient_cap
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.basis10_coefficient_cap
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.basis01_coefficient_cap
end Round8AnalyticExpected
