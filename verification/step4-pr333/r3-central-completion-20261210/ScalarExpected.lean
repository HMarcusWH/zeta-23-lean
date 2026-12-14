import Mathlib.Data.Real.Basic

namespace R3CentralCompletionExpected

def OriginalCapBudget : Prop :=
  ∀ (size logSize rows chosen missing scale height index : ℝ),
    1000 ≤ size → 64 ≤ logSize → 0 < rows → 0 ≤ missing → size ≤ scale →
    chosen + missing = rows → (1 - 4 / size ^ 2) * rows ≤ chosen →
    |height| ≤ size ^ 3 → index ≤ 15 * rows * scale →
    0 < chosen ∧
      (2 * rows + chosen) * scale + 2 * index + missing * (size ^ 3 / 8 - height) ≤
        chosen * (logSize * scale)

end R3CentralCompletionExpected
