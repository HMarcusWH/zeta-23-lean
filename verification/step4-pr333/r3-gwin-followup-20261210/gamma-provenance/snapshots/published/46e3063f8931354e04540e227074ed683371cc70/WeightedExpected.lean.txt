import Zeta23.Step4Compression.Weighted.S1.Targets
import Zeta23.Step4Compression.Weighted.S2.Targets
import Zeta23.ExceptionalZero.NontrivialZeroConversion
import Zeta23Arithmetic.NativePrincipal
import Zeta23Arithmetic.New.Heights.Heights

namespace Step4PR333Expected.Weighted
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common Filter Set MeasureTheory
open Zeta23Arithmetic.Principal Zeta23.CCM
open scoped Topology
noncomputable section

def S201 : Prop :=
  ∀ (d : Nat.Primes) (β : ℝ) (ρ : ℂ), AllowedPrime d →
    1 / 2 < β → β < 1 → ρ ∈ Zeta23.zetaZeroConfig.carrier → β < ρ.re →
    TwistsAvoid d β |ρ.im| →
    (∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)) → False

def S202 : Prop :=
  Zeta23.Step4Compression.Weighted.S2.selected_prime_pointwise_supplier_target →
    RiemannHypothesis

def S1SelectedC : Prop :=
  Zeta23.Step4Compression.Weighted.S1.selected_prime_cofinal_supplier_target →
    RiemannHypothesis

def I33303 : Prop :=
  ∀ κ : ℝ, 0 ≤ κ →
    (∀ d : Nat.Primes, AllowedPrime d → ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ weightedEnergy d Y ≤ C * Y ^ κ) →
    displacement ≤ κ / 3

def I33302a : Prop :=
  ∀ d : Nat.Primes, AllowedPrime d → ∀ t : ℝ, 0 < t →
    (∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (t - 1 / 2)) →
    ∀ᶠ Y : ℝ in atTop, weightedEnergy d Y ≤ Y ^ (3 * t) / (2 * t)

def I33305b : Prop :=
  (∀ d : Nat.Primes, AllowedPrime d → ∀ η : ℝ, 0 < η →
    ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (-1 / 2 + η)) →
    ∀ β : ℝ, 1 / 2 < β → β < 1 → PrincipalWeightedUpper β

def MomentBound (E : ℝ → ℝ) (R t : ℝ) : Prop :=
  (∀ v ≥ 0, |E v| ≤ t * Real.exp v) ∧ ∀ k : ℕ,
    let F v := v ^ k * Real.exp (-3 * v) * E v
    IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ (k.factorial : ℝ) * t / R ^ k

def GWIN01 : Prop :=
  ∀ (E E' : ℝ → ℝ) (r r' : ℂ → ℂ), IsPolar E r → IsPolar E' r' →
    ∃ R : ℝ, 3 < R ∧ R < 4 ∧
      ∀ᶠ t : ℝ in atTop, MomentBound E R t ∧ MomentBound E' R t

end
end Step4PR333Expected.Weighted
