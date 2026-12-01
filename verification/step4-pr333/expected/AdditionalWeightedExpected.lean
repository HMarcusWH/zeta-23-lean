import Zeta23Arithmetic.New.Heights.Heights
import Zeta23Arithmetic.New.Endgame.OneSidedCriterion
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.Targets
open Filter Set MeasureTheory
open scoped Topology
namespace Step4PR333Expected.AdditionalWeighted
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
noncomputable section

def S401 : Prop :=
  ∀ (d H L V δ cost : ℝ) (z : PrimePadicIso → ℂ) (z₀ : ℂ),
    z₀ ≠ 0 → (∀ ι, z ι ≠ 0) →
    HeightLe (2 * d * (2 * L - H)) (fun ι => z₀ ^ 2 / z ι ^ 2) →
    HeightLe (V + 2 * δ + cost) (fun ι => z ι / z₀) →
    d * (H - 2 * L) ≤ V + 2 * δ + cost

def GWIN02 : Prop :=
  ∀ k : ℕ, let Z : ℝ := (k.factorial : ℝ) / (3 : ℝ)^(k+1)
    0 < Z ∧ (∫ v : ℝ in Ioi 0, v^k * Real.exp (-3*v) / Z) = 1

def S34S05 : Prop :=
  ∀ (d : Nat.Primes) (M : ℕ) [NeZero M] (s C : ℝ),
    (∀ᶠ t : ℝ in atTop, ∀ A ∈ Icc 0 (Real.exp t),
      ∃ u ∈ Icc t (t ^ 2),
        primeError (d : ℕ) M (Real.exp u) - A * primeError (d : ℕ) 1 (Real.exp u) ≤
          Real.exp (-t)) →
    ∀ᶠ x : ℝ in atTop, balanced_residual d M s C x →
      primeError (d : ℕ) M x ≤ (C+1)*x^(-1/2+s)

end
end Step4PR333Expected.AdditionalWeighted
