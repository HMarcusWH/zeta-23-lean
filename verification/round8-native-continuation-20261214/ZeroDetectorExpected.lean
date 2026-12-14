import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ZeroDetector

/- Independent actual-zero detector. No abstract transform equation, chosen
   zero carrier, finite energy or assumed lower bound appears in this target.
   The physical tail begins at J+1 and the coefficient uses the complex norm. -/

noncomputable section
open scoped Topology
open Filter MeasureTheory
open Zeta23.Step4Compression.Native.ExactPrefixEnergy

namespace Round8ContinuationZeroDetectorExpected

def E_energy_tail : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  energy J o e = ∫ x : ℝ in Set.Ioi ((J : ℝ) + 1), residual J o e x ^ 2 / x ^ 2
example : E_energy_tail := energy_eq_integral_tail

def E_transform_tail : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  ∀ s : ℂ, 0 < s.re → residualMellin J o e s =
    ∫ x : ℝ in Set.Ioi ((J : ℝ) + 1), (residual J o e x : ℂ) * (x : ℂ) ^ (-s - 1)
example : E_transform_tail := residualMellin_eq_integral_tail

def E_at_zero : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 < ρ.re → ρ.re < 1 →
  residualMellin J o e ρ = 1 / ρ
example : E_at_zero := residualMellin_at_actual_right_zero

def E_weighted : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  ∀ s : ℂ, 1 / 2 < s.re →
  ‖residualMellin J o e s‖ ^ 2 ≤ energy J o e /
    ((2 * s.re - 1) * ((J : ℝ) + 1) ^ (2 * s.re - 1))
example : E_weighted := residualMellin_norm_sq_le_energy

def E_actual_lower : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 < ρ.re → ρ.re < 1 →
  (2 * ρ.re - 1) / ‖ρ‖ ^ 2 * ((J : ℝ) + 1) ^ (2 * ρ.re - 1) ≤ energy J o e
example : E_actual_lower := energy_lower_at_actual_right_zero

def E_positive_coefficient : Prop := ∀ ρ : ℂ, 1 / 2 < ρ.re →
  0 < (2 * ρ.re - 1) / ‖ρ‖ ^ 2
example : E_positive_coefficient := right_zero_energy_constant_pos

def E_dyadic_lower : Prop := ∀ (n : ℕ) (o e : ℝ) (ρ : ℂ),
  riemannZeta ρ = 0 → 1 / 2 < ρ.re → ρ.re < 1 →
  (2 * ρ.re - 1) / ‖ρ‖ ^ 2 *
    (((2 ^ (n + 1) : ℕ) : ℝ) + 1) ^ (2 * ρ.re - 1) ≤ energy (2 ^ (n + 1)) o e
example : E_dyadic_lower := dyadic_energy_lower_at_actual_right_zero

def E_cofinal : Prop := ∀ (o e : ℝ) (ρ : ℂ),
  riemannZeta ρ = 0 → 1 / 2 < ρ.re → ρ.re < 1 →
  Tendsto (fun n : ℕ => energy (2 ^ (n + 1)) o e) atTop atTop
example : E_cofinal := dyadic_energy_tendsto_atTop_of_actual_right_zero

#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_eq_integral_tail
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residualMellin_eq_integral_tail
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residualMellin_at_actual_right_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residualMellin_norm_sq_le_energy
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_lower_at_actual_right_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.right_zero_energy_constant_pos
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.dyadic_energy_lower_at_actual_right_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.dyadic_energy_tendsto_atTop_of_actual_right_zero

end Round8ContinuationZeroDetectorExpected
