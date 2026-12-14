import Zeta23.Step4Compression.Analytic.GWIN.GammaWindow

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

namespace GWINQualification

-- Written from the GWIN.03 contract: the event is uniform in the whole
-- coefficient interval, and it includes both the raw bound and decay.
def SignedMeanUniform : Prop :=
  ∀ (f g : ℝ → ℝ) (R : ℝ), 3 < R →
    (∀ᶠ t : ℝ in Filter.atTop,
      ((∀ v ≥ 0, |f v| ≤ t * Real.exp v) ∧
        ∀ n : ℕ,
          IntegrableOn (fun v => v^n * Real.exp (-3*v) * f v) (Ioi 0) ∧
          |∫ v in Ioi 0, v^n * Real.exp (-3*v) * f v| ≤
            (n.factorial:ℝ)*t/R^n) ∧
      ((∀ v ≥ 0, |g v| ≤ t * Real.exp v) ∧
        ∀ n : ℕ,
          IntegrableOn (fun v => v^n * Real.exp (-3*v) * g v) (Ioi 0) ∧
          |∫ v in Ioi 0, v^n * Real.exp (-3*v) * g v| ≤
            (n.factorial:ℝ)*t/R^n)) →
    ∀ᶠ t : ℝ in Filter.atTop, ∀ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp t →
      let n := Nat.ceil (t^2/9)
      (|∫ v in Ioi 0, v^n * Real.exp (-3*v) * (f v-A*g v)| /
        ((n.factorial:ℝ)/3^(n+1)) ≤ 3*t*(1+A)*(3/R)^n) ∧
      3*t*(1+A)*(3/R)^n ≤ Real.exp (-t)/4

example : SignedMeanUniform :=
  Zeta23.Step4Compression.Analytic.GWIN.gamma_signed_mean_uniform_eventually

#print axioms Zeta23.Step4Compression.Analytic.GWIN.gamma_signed_mean_uniform_eventually

end GWINQualification
