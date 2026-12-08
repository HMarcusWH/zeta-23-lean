import Zeta23.Step4Compression.Weighted.S1.CountingDefinitions
import Zeta23.Step4Compression.Weighted.S2.Targets

noncomputable section
open Filter Set
open scoped Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1 Zeta23.Step4Compression.Weighted.S2

namespace Step4PR333Expected.FixedPrimePopulation

def AvoidanceMass : Prop :=
  ∀ (b T : ℝ), 1 / 2 < b → 0 ≤ T →
    MassInf {d | AllowedPrime d ∧ TwistsAvoid d b T}

def SelectedCofinal : Prop :=
  selected_prime_pointwise_supplier_target → selected_prime_cofinal_supplier_target

def RichRates : Prop :=
  ∀ (s : ℕ → ℝ), (∀ i, 0 < s i) → Tendsto s atTop (𝓝 0) →
    (∀ i, CountRich {d | AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ C * x ^ (s i - 1 / 2)}) →
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
      selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target

def SummableExceptions : Prop :=
  ∀ (s : ℕ → ℝ), (∀ i, 0 < s i) → Tendsto s atTop (𝓝 0) →
    (∀ i, Summable (MassWeight {d | AllowedPrime d ∧ ¬ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ C * x ^ (s i - 1 / 2)})) →
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
      selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target

end Step4PR333Expected.FixedPrimePopulation
