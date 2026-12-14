import Mathlib.Data.Real.Basic

/-!
Literal supplemental expectation for the selected-prefix scalar aggregate.
Authored for central integration; this is not presented as the earlier delivered
archive fixture or as a historically predating freeze. No candidate is imported.
The ten real parameters and eleven explicit hypotheses retain all 21 binders.
This estimate has no selected-index or normalization existence conclusion.
-/

namespace Step4PR333IntegrationExpected.SelectedPrefixBudget

def Aggregate : Prop :=
  ∀ (b ell d n k B L H δ C : ℝ),
    4 ≤ b →
    0 ≤ d →
    0 ≤ k →
    64 ≤ ell →
    b ≤ L →
    L = ell * B →
    n + k = d →
    k * b ^ 2 ≤ 4 * d →
    δ ≤ 15 * d * L →
    |H| ≤ b ^ 3 →
    C ≤ k * b ^ 3 / 8 →
    (2 * d + n) * L + 2 * δ + C - k * H ≤ n * (ell ^ 2 * B)

end Step4PR333IntegrationExpected.SelectedPrefixBudget
