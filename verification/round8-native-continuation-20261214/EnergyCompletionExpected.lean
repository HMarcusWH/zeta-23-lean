import Zeta23.Step4Compression.Native.ExactPrefixEnergy.EnergyUpper
import Zeta23.Step4Compression.Native.ExactPrefixEnergy.DirichletParity

/- Independent elementary endpoint bound and all-cutoff complex parity
   recurrences. The infinite halving expression has finite support proved
   separately, and the zero cutoff is explicitly retained. -/

noncomputable section
open scoped BigOperators
open Zeta23.Step4Compression.Native.ExactPrefixEnergy

namespace Round8ContinuationEnergyCompletionExpected

example (N : ℕ) (s : ℂ) : moebiusDirichlet N s =
    ∑ d ∈ Finset.Ioc 0 N, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) := rfl
example (N : ℕ) (s : ℂ) : oddMoebiusDirichlet N s =
    ∑ d ∈ Finset.Ioc 0 N with Odd d,
      (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) := rfl
example (N : ℕ) (s : ℂ) : evenMoebiusDirichlet N s =
    ∑ d ∈ Finset.Ioc 0 N with Even d,
      (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) := rfl

def E_tail_bound : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  energy J o e ≤ residualBound J o e ^ 2 / ((J : ℝ) + 1)
example : E_tail_bound := energy_le_residualBound_sq_div_prefix

def E_linear_bound : Prop := ∀ (J : ℕ) (o e : ℝ), 0 < J → Even J →
  energy J o e ≤ (2 * coefficientCap o e + 1) ^ 2 * (J : ℝ)
example : E_linear_bound := energy_le_linear_coefficientCap

def E_zero : Prop := ∀ s : ℂ, moebiusDirichlet 0 s = 0
example : E_zero := moebiusDirichlet_zero
def E_odd_zero : Prop := ∀ s : ℂ, oddMoebiusDirichlet 0 s = 0
example : E_odd_zero := oddMoebiusDirichlet_zero
def E_even_zero : Prop := ∀ s : ℂ, evenMoebiusDirichlet 0 s = 0
example : E_even_zero := evenMoebiusDirichlet_zero

def E_decomposition : Prop := ∀ (N : ℕ) (s : ℂ),
  moebiusDirichlet N s = oddMoebiusDirichlet N s + evenMoebiusDirichlet N s
example : E_decomposition := moebiusDirichlet_eq_odd_add_even

def E_even_halving : Prop := ∀ (N : ℕ) (s : ℂ),
  evenMoebiusDirichlet N s = -((2 : ℂ) ^ (-s)) * oddMoebiusDirichlet (N / 2) s
example : E_even_halving := evenMoebiusDirichlet_eq_halved

def E_signed_halving : Prop := ∀ (N : ℕ) (s : ℂ),
  moebiusDirichlet N s = oddMoebiusDirichlet N s -
    (2 : ℂ) ^ (-s) * oddMoebiusDirichlet (N / 2) s
example : E_signed_halving := moebiusDirichlet_eq_odd_sub_halved

def E_finite : Prop := ∀ (N : ℕ) (s : ℂ),
  oddMoebiusDirichlet N s = ∑ j ∈ Finset.range N,
    (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s
example : E_finite := oddMoebiusDirichlet_eq_finite_halving_sum

def E_tail_zero : Prop := ∀ (N j : ℕ) (s : ℂ), N ≤ j →
  (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s = 0
example : E_tail_zero := dirichlet_halving_term_eq_zero

def E_summable : Prop := ∀ (N : ℕ) (s : ℂ),
  Summable (fun j : ℕ => (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s)
example : E_summable := dirichlet_halving_summable

def E_complete : Prop := ∀ (N : ℕ) (s : ℂ),
  oddMoebiusDirichlet N s = ∑' j : ℕ,
    (2 : ℂ) ^ (-(j : ℂ) * s) * moebiusDirichlet (N / 2 ^ j) s
example : E_complete := oddMoebiusDirichlet_eq_complete_halving_sum

#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_le_residualBound_sq_div_prefix
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.energy_le_linear_coefficientCap
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.moebiusDirichlet_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.oddMoebiusDirichlet_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.evenMoebiusDirichlet_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.moebiusDirichlet_eq_odd_add_even
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.evenMoebiusDirichlet_eq_halved
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.moebiusDirichlet_eq_odd_sub_halved
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.oddMoebiusDirichlet_eq_finite_halving_sum
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.dirichlet_halving_term_eq_zero
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.dirichlet_halving_summable
#print axioms Zeta23.Step4Compression.Native.ExactPrefixEnergy.oddMoebiusDirichlet_eq_complete_halving_sum

end Round8ContinuationEnergyCompletionExpected
