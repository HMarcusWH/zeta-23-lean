import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ContinuousMean
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.StepIntegral

/- Independent consumers: transcribed from the frozen energy continuation
   contract and the archived complete-energy formula. Positive-index sums,
   signed cross terms, convergence, the full integration domain and the
   unchanged actual source are checked separately. -/

noncomputable section
open scoped BigOperators
open MeasureTheory
open Zeta23.Step4Compression.Native.ExactPrefixEnergy

namespace Round8ContinuationEnergyExpected

example (J : ℕ) (o e : ℝ) :
    energy J o e = ∑' n : ℕ, residual J o e ((n : ℝ) + 1) ^ 2 /
      (((n : ℝ) + 1) * ((n : ℝ) + 2)) := rfl

example (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ) :
    crossEnergy J o₁ e₁ o₂ e₂ = ∑' n : ℕ,
      (residual J o₁ e₁ ((n : ℝ) + 1) * residual J o₂ e₂ ((n : ℝ) + 1)) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2)) := rfl

def E_mean : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  (∫ x in (0 : ℝ)..(commonPeriod J : ℝ), residual J o e x) = 0
example : E_mean := residual_period_mean_zero

def E_cells : Prop := ∀ (J : ℕ) (o e : ℝ) (k : ℕ),
  (∫ x in (k : ℝ)..(k : ℝ) + 1, residual J o e x) = residual J o e (k : ℝ)
example : E_cells := residual_integral_unit_cell

def E_cell_weight : Prop := ∀ (k : ℝ), 0 < k →
  (∫ x in k..k + 1, (x ^ 2)⁻¹) = 1 / (k * (k + 1))
example : E_cell_weight := integral_inverse_square_unit_cell

def E_full_convergence : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  HasSum (fun n : ℕ => residual J o e ((n : ℝ) + 1) ^ 2 /
    (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    (∫ x : ℝ in Set.Ioi 1, residual J o e x ^ 2 / x ^ 2)
example : E_full_convergence := energy_hasSum_integral

def E_summable : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  Summable (fun n : ℕ => residual J o e ((n : ℝ) + 1) ^ 2 /
    (((n : ℝ) + 1) * ((n : ℝ) + 2)))
example : E_summable := energy_summable

def E_integrable : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  IntegrableOn (fun x : ℝ => residual J o e x ^ 2 / x ^ 2) (Set.Ioi 1)
example : E_integrable := energy_integrable

def E_complete_identity : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  energy J o e = ∫ x : ℝ in Set.Ioi 1, residual J o e x ^ 2 / x ^ 2
example : E_complete_identity := energy_eq_complete_integral

def E_positive : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J → 0 < energy J o e
example : E_positive := energy_pos

def E_cross_absolute : Prop := ∀ (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ), 0 < J → Even J →
  Summable (fun n : ℕ => |(residual J o₁ e₁ ((n : ℝ) + 1) *
    residual J o₂ e₂ ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2))|)
example : E_cross_absolute := cross_energy_summable_abs

def E_cross_signed : Prop := ∀ (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ), 0 < J → Even J →
  Summable (fun n : ℕ => (residual J o₁ e₁ ((n : ℝ) + 1) *
    residual J o₂ e₂ ((n : ℝ) + 1)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
example : E_cross_signed := cross_energy_summable

def E_cross_integrable : Prop := ∀ (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ), 0 < J → Even J →
  IntegrableOn (fun x : ℝ => (residual J o₁ e₁ x * residual J o₂ e₂ x) / x ^ 2)
    (Set.Ioi 1)
example : E_cross_integrable := cross_energy_integrable

def E_cross_complete : Prop := ∀ (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ), 0 < J → Even J →
  crossEnergy J o₁ e₁ o₂ e₂ =
    ∫ x : ℝ in Set.Ioi 1, (residual J o₁ e₁ x * residual J o₂ e₂ x) / x ^ 2
example : E_cross_complete := cross_energy_eq_complete_integral

#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_period_mean_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_integral_unit_cell
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.integral_inverse_square_unit_cell
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_hasSum_integral
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_summable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_integrable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_eq_complete_integral
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_pos
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.cross_energy_summable_abs
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.cross_energy_summable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.cross_energy_integrable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.cross_energy_eq_complete_integral

end Round8ContinuationEnergyExpected
