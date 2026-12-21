import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Plancherel

/- Independent full-frequency formula from the frozen A07 contract. The
   no-2*pi Fourier convention, positive log domain, real source cast,
   L1/L2 conditions and exact denominator are all explicit. -/

noncomputable section
open scoped Topology
open MeasureTheory
open Zeta23.Step4Compression.Native.ExactPrefixEnergy
open Zeta23.Step4Compression.Native.ExactPrefixEnergy.FourierFoundation

namespace Round8ContinuationPlancherelExpected

example (f : ℝ → ℂ) (ξ : ℝ) : logFourier f ξ =
    ∫ u : ℝ, Complex.exp (-((ξ * u : ℝ) : ℂ) * Complex.I) * f u := rfl

def E_generic_plancherel : Prop := ∀ f : ℝ → ℂ, Integrable f → MemLp f 2 →
  Integrable (fun ξ : ℝ => ‖logFourier f ξ‖ ^ 2) ∧
    (∫ u : ℝ, ‖f u‖ ^ 2) = 1 / (2 * Real.pi) * ∫ ξ : ℝ, ‖logFourier f ξ‖ ^ 2
example : E_generic_plancherel := fun _ hf1 hf2 => logFourier_plancherel hf1 hf2

example (J : ℕ) (o e : ℝ) : logResidual J o e =
    (Set.Ioi (0 : ℝ)).indicator (fun u =>
      ((Real.exp (-u / 2) * residual J o e (Real.exp u) : ℝ) : ℂ)) := rfl

def E_L1 : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J → Integrable (logResidual J o e)
example : E_L1 := logResidual_integrable

def E_L2 : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J → MemLp (logResidual J o e) 2
example : E_L2 := logResidual_memLp_two

def E_squared_integrable : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  Integrable (fun u : ℝ => ‖logResidual J o e u‖ ^ 2)
example : E_squared_integrable := logResidual_sq_integrable

def E_physical_energy : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  (∫ u : ℝ, ‖logResidual J o e u‖ ^ 2) = energy J o e
example : E_physical_energy := logResidual_integral_norm_sq

def E_transform : Prop := ∀ (J : ℕ) (o e t : ℝ),
  logFourier (logResidual J o e) t =
    residualMellin J o e ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
example : E_transform := logResidual_logFourier_eq_mellin

def E_line_norm : Prop := ∀ t : ℝ,
  ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2
example : E_line_norm := critical_line_norm_sq

def E_frequency_integrable : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  Integrable (fun t : ℝ =>
    ‖1 - riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      sourceDirichlet J o e ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
      ((1 / 4 : ℝ) + t ^ 2))
example : E_frequency_integrable := mellin_plancherel_integrable

def E_plancherel : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  energy J o e = 1 / (2 * Real.pi) * ∫ t : ℝ,
    ‖1 - riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      sourceDirichlet J o e ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
      ((1 / 4 : ℝ) + t ^ 2)
example : E_plancherel := energy_eq_mellin_plancherel

#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.logResidual_integrable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.FourierFoundation.logFourier_plancherel
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.logResidual_memLp_two
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.logResidual_sq_integrable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.logResidual_integral_norm_sq
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.logResidual_logFourier_eq_mellin
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.critical_line_norm_sq
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.mellin_plancherel_integrable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_eq_mellin_plancherel

end Round8ContinuationPlancherelExpected
