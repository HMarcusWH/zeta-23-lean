import Zeta23.Step4Compression.Native.ThetaPrimeBands.Scale

/- Independent consumers transcribed from the frozen Scale.contracts.md.
   Literal constructor correspondences prevent replacing the printed source. -/
noncomputable section
open Zeta23.Step4Compression.Native.ThetaPrimeBands
namespace Round8ScaleExpected

example (δ : ℝ) : admissibleDelta δ = (0 < δ ∧ δ < 1 / 1000) := rfl
example (δ : ℝ) : scaleA δ = 1 / 2 - δ := rfl
example (δ : ℝ) : scaleKappa δ = δ / 1000 := rfl
example (β : ℝ) : deltaForRightZero β = min (1 / 2000) ((β - 1 / 2) / 8) := rfl
example (β δ : ℝ) : fixedZeroMargin β δ = β - 1 / 2 - δ - scaleA δ * scaleKappa δ := rfl
example (δ m : ℝ) : primeHorizon δ m = m ^ (1 / scaleA δ) := rfl
example (δ m : ℝ) : excessMargin δ m = m ^ (-1 + scaleKappa δ) := rfl
example (δ m : ℝ) : lowerPrimeWindow δ m = primeHorizon δ m * m ^ (-2 * scaleKappa δ) := rfl

def E_delta : Prop := ∀ (β : ℝ), 1 / 2 < β →
  admissibleDelta (deltaForRightZero β) ∧ 4 * deltaForRightZero β < β - 1 / 2
example : E_delta := delta_for_right_zero_valid

def E_parameters : Prop := ∀ (δ : ℝ), admissibleDelta δ →
  0 < scaleA δ ∧ scaleA δ < 1 / 2 ∧
  0 < scaleKappa δ ∧ scaleKappa δ < 1 / 1000000
example : E_parameters := scale_parameter_bounds

def E_positive_margin : Prop := ∀ (β δ : ℝ), admissibleDelta δ →
  4 * δ < β - 1 / 2 → 0 < fixedZeroMargin β δ
example : E_positive_margin := fixed_zero_margin_pos

def E_sensor : Prop := ∀ (δ : ℝ), admissibleDelta δ →
  (2 + 60 * scaleKappa δ) * scaleA δ < 1
example : E_sensor := sensor_cost_exponent_lt_one

def E_horizon : Prop := ∀ (δ m : ℝ), admissibleDelta δ → 0 < m →
  primeHorizon δ m ^ scaleA δ = m
example : E_horizon := prime_horizon_pow_scaleA

def E_prime_power : Prop := ∀ (δ m : ℝ), admissibleDelta δ → 0 < m →
  lowerPrimeWindow δ m ^ (-(1 : ℝ) / 2) / excessMargin δ m = primeHorizon δ m ^ (-δ)
example : E_prime_power := prime_power_margin_ratio

def E_hoeffding : Prop := ∀ (δ m : ℝ), admissibleDelta δ → 0 < m →
  excessMargin δ m ^ (2 : ℕ) * lowerPrimeWindow δ m = primeHorizon δ m ^ (2 * δ)
example : E_hoeffding := hoeffding_margin_identity

def E_zero_margin : Prop := ∀ (β δ m : ℝ), admissibleDelta δ → 0 < m →
  primeHorizon δ m ^ (-(1 - β)) / excessMargin δ m =
    primeHorizon δ m ^ fixedZeroMargin β δ
example : E_zero_margin := fixed_zero_margin_ratio

#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.delta_for_right_zero_valid
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.scale_parameter_bounds
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.fixed_zero_margin_pos
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.sensor_cost_exponent_lt_one
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.prime_horizon_pow_scaleA
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.prime_power_margin_ratio
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.hoeffding_margin_identity
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.fixed_zero_margin_ratio
end Round8ScaleExpected
