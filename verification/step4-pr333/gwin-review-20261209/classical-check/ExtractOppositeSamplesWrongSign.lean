import Mathlib.Tactic.Linarith

namespace Zeta23.Step4Compression.Analytic.GWIN

theorem abs_le_of_opposite_diagonal_samples {v w z ε δ : ℝ}
    (upper : w ≤ ε) (lower : -z ≤ ε)
    (hw : |w - v| ≤ δ) (hz : |z - v| ≤ δ) :
    |v| ≤ ε + δ := by
  obtain ⟨hwlo, _⟩ := abs_le.mp hw
  obtain ⟨_, hzhi⟩ := abs_le.mp hz
  exact abs_le.mpr ⟨by linarith only [lower, hzhi],
    by linarith only [upper, hwlo]⟩

end Zeta23.Step4Compression.Analytic.GWIN

-- Must be rejected for the wrong sign, after the exact extracted theorem checks.
example {v w z ε δ : ℝ} (upper : w ≤ ε) (wrongLower : z ≤ ε)
    (hw : |w - v| ≤ δ) (hz : |z - v| ≤ δ) : |v| ≤ ε + δ :=
  Zeta23.Step4Compression.Analytic.GWIN.abs_le_of_opposite_diagonal_samples upper wrongLower hw hz
