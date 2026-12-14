import Zeta23Arithmetic.New.Endgame.OneSidedCriterion

/-! Read the common radius and linear window directly from M51, Sections 2 and 4.
The final proposition is the exact preserved GWIN.06 consumer. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

namespace Step4PR333Expected.M51Polar

def FixedMomentBound (E : ℝ → ℝ) (R B : ℝ) : Prop :=
  (∀ v ≥ 0, |E v| ≤ B * Real.exp v) ∧
  ∀ k : ℕ, let F v := v ^ k * Real.exp (-3 * v) * E v
    IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ (k.factorial : ℝ) * B / R ^ k

def CommonRadius : Prop :=
  ∀ (E E' : ℝ → ℝ) (r r' : ℂ → ℂ), IsPolar E r → IsPolar E' r' →
    ∃ R B : ℝ, 3 < R ∧ R < 4 ∧ 1 ≤ B ∧
      FixedMomentBound E R B ∧ FixedMomentBound E' R B

def LinearWindow : Prop :=
  ∀ (E E' : ℝ → ℝ) (r r' : ℂ → ℂ), IsPolar E r → IsPolar E' r' →
    ∀ α τ : ℝ, 0 ≤ α → 0 ≤ τ →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ X ∈ Icc 0 (Real.exp (α * T)),
        ∃ u ∈ Icc T (C * T), E u - X * E' u ≤ Real.exp (-τ * T)

def GWIN06 : Prop :=
  ∀ (E E' : ℝ→ℝ) (r r' : ℂ→ℂ), IsPolar E r → IsPolar E' r' →
    ∀ᶠ t : ℝ in atTop, ∀ X ∈ Icc 0 t.exp,
      ∃ u ∈ Icc t (t^2), E u-X*E' u≤(-t).exp

end Step4PR333Expected.M51Polar
