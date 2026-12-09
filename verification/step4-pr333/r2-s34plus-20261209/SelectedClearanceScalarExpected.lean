import Mathlib.Data.Real.Basic

/-! Independent literal expectations frozen before the R2-03 proof body.
These are scalar support propositions, not the independent index supplier. -/

namespace R2S34PlusScalarExpected

def Gap : Prop :=
  ∀ (L d n B h ell ellp : ℝ),
    64 ≤ L → 0 < d → d / 2 ≤ n → 0 < B →
    (L ^ 41 - 1) * B < h → ell ≤ 3 * L → 1 ≤ ellp →
    (5 * d * ell * B) * L ^ 39 < n * h * ellp

end R2S34PlusScalarExpected
