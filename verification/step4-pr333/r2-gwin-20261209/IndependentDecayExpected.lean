import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Independently authored literal propositions for the R2 fixed-modulus decay
support. This fixture was authored by the Gamma audit agent after the candidate
author reported that a candidate existed, without reading its proof, and before
any compilation. It is not a historical pre-candidate freeze.
It imports no project candidate, IsPolar theorem, AP PNT supplier or endpoint.
-/

noncomputable section
open Filter
open scoped Topology

namespace R2GWINIndependentExpected

def FixedPowerLogAbsorption : Prop :=
  ∀ {C c beta B : ℝ}, 0 < C → 0 < c → beta < 1 →
    ∀ᶠ x : ℝ in atTop,
      C * x ^ beta * (Real.log x) ^ B ≤
        x * Real.exp (-c * ((Real.log x) ^ (3 / 5 : ℝ) /
          (Real.log (Real.log x)) ^ (1 / 5 : ℝ)))

def LinearErrorNotAbsorbed : Prop :=
  ∀ {c : ℝ}, 0 < c →
    ¬ (∀ᶠ x : ℝ in atTop,
      x ≤ x * Real.exp (-c * ((Real.log x) ^ (3 / 5 : ℝ) /
        (Real.log (Real.log x)) ^ (1 / 5 : ℝ))))

end R2GWINIndependentExpected
