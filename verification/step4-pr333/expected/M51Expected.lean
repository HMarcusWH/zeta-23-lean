import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Separately written proposed expected statements. No proof-body import.
These are not a reviewed frozen elaborated type digest. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace M51Expected

def GammaIntegral : Prop := ∀ (k : ℕ) (r : ℝ), 0 < r →
  (∫ v : ℝ in Ioi 0, v ^ k * exp (-r * v)) = (k.factorial : ℝ) / r ^ (k + 1)

def Moment (f : ℝ → ℝ) (R B : ℝ) : Prop :=
  (∀ v ≥ 0, |f v| ≤ B * exp v) ∧
  (∀ k : ℕ, IntegrableOn (fun v => v ^ k * exp (-3 * v) * f v) (Ioi 0) ∧
    |∫ v in Ioi 0, v ^ k * exp (-3 * v) * f v| ≤ (k.factorial : ℝ) * B / R ^ k)

def LinearWindow : Prop := ∀ (f g : ℝ → ℝ) (R B α τ : ℝ),
  3 < R → 1 ≤ B → 0 ≤ α → 0 ≤ τ → Moment f R B → Moment g R B →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ A ∈ Icc 0 (exp (α * T)), ∃ u ∈ Icc T (C * T), f u - A * g u ≤ exp (-τ * T)

end M51Expected
