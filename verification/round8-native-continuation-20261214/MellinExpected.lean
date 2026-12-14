import Zeta23.Step4Compression.Native.ExactPrefixEnergy.Mellin

/- Independent targets from the archived exact-energy Sections 3–4 and the
   frozen continuation contract. The explicit inner real coefficient cast
   is essential: a polymorphic constructor specialized at complex values
   would not check the intended real source transport. -/

noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
open Zeta23.Step4Compression.Native.ExactPrefixEnergy

namespace Round8ContinuationMellinExpected

def E_zeta_bernoulli : Prop := ∀ s : ℂ, 0 < s.re → s ≠ 1 →
  riemannZeta s = s / (s - 1) - 1 / 2 - s *
    ∫ x : ℝ in Set.Ioi 1, (((Int.fract x - 1 / 2 : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1)
example : E_zeta_bernoulli := fun _ h0 h1 => MellinFoundation.zeta_eq_bernoulli h0 h1

example (J : ℕ) (o e : ℝ) (s : ℂ) : sourceDirichlet J o e s =
    ∑ d ∈ sourceSupport J, ((repairedWeight J o e d : ℝ) : ℂ) * (d : ℂ) ^ (-s) := rfl
example (J : ℕ) (o e : ℝ) (s : ℂ) : residualMellin J o e s =
    ∫ x : ℝ in Set.Ioi 1, (residual J o e x : ℂ) * (x : ℂ) ^ (-s - 1) := rfl

def E_integrable : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  ∀ s : ℂ, 0 < s.re →
  IntegrableOn (fun x : ℝ => (residual J o e x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi 1)
example : E_integrable := residual_mellin_integrable

def E_source_balance : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  sourceDirichlet J o e 1 = 0
example : E_source_balance := sourceDirichlet_one_eq_zero

def E_entire : Prop := ∀ (J : ℕ) (o e : ℝ), Differentiable ℂ (sourceDirichlet J o e)
example : E_entire := sourceDirichlet_differentiable

def E_transform : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  ∀ s : ℂ, 0 < s.re → s ≠ 1 →
  residualMellin J o e s = (1 - riemannZeta s * sourceDirichlet J o e s) / s
example : E_transform := residual_mellin_eq

def E_removable : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  Tendsto (fun s : ℂ => riemannZeta s * sourceDirichlet J o e s)
    (𝓝[≠] 1) (𝓝 (deriv (sourceDirichlet J o e) 1))
example : E_removable := zeta_sourceDirichlet_removable

def E_scaled_fract : Prop := ∀ a : ℝ, 1 ≤ a → ∀ s : ℂ, 0 < s.re → s ≠ 1 →
  (∫ x : ℝ in Set.Ioi 1, ((Int.fract (x / a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
    1 / ((a : ℂ) * (s - 1)) - (a : ℂ) ^ (-s) * riemannZeta s / s
example : E_scaled_fract := fract_mellin_scaled

#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_mellin_integrable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.MellinFoundation.zeta_eq_bernoulli
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.sourceDirichlet_one_eq_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.sourceDirichlet_differentiable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.residual_mellin_eq
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.zeta_sourceDirichlet_removable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.fract_mellin_scaled

end Round8ContinuationMellinExpected
