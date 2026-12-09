import Zeta23.OPICATerminal.Analytic.Weighted.PrimeErrorSource

/-! Literal R2-S2 residue-quantization propositions, authored before the candidate
proof module. No candidate import, theorem alias, or new arithmetic assumption.
The original S2 frozen expectations and registry are untouched. -/

noncomputable section
open DirichletCharacter
open scoped BigOperators

namespace Zeta23.Step4Compression.Weighted.S2.R2Expected
open Zeta23.OPICATerminal.Weighted

def ResidueOrdersExact : Prop :=
  ∀ (d : Nat.Primes) {ρ : ℂ}, ρ ≠ 0 → ρ ≠ 1 →
    (weightedResidue d ρ = 0 ↔
      (∑ χ : DirichletCharacter ℂ 18480,
        analyticOrderNatAt (entireL χ) ρ) =
      ∑ χ : DirichletCharacter ℂ 18480,
        analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) ρ)

def ResidueNormalizedLower : Prop :=
  ∀ (d : Nat.Primes) {ρ : ℂ}, ρ ≠ 0 → ρ ≠ 1 →
    weightedResidue d ρ ≠ 0 →
      1 ≤ (Nat.totient 18480 : ℝ) * ‖ρ * (1 - ρ)‖ * ‖weightedResidue d ρ‖

def ResidueSubquantum : Prop :=
  ∀ (d : Nat.Primes) {ρ : ℂ}, ρ ≠ 0 → ρ ≠ 1 →
    (Nat.totient 18480 : ℝ) * ‖ρ * (1 - ρ)‖ * ‖weightedResidue d ρ‖ < 1 →
      weightedResidue d ρ = 0

def ResidueFiniteBox : Prop :=
  ∀ (d : Nat.Primes) {ρ : ℂ} {T : ℝ},
    0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T → weightedResidue d ρ ≠ 0 →
      1 ≤ (Nat.totient 18480 : ℝ) * (1 + T ^ 2) * ‖weightedResidue d ρ‖

end Zeta23.Step4Compression.Weighted.S2.R2Expected
