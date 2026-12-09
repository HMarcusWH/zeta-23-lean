import Zeta23.Step4Compression.Analytic.GWIN.FixedConductorCentering

open Zeta23.Step4Compression.Analytic.GWIN

-- This file must be rejected: `z ≤ ε` does not supply `-z ≤ ε`.
example {v w z ε δ : ℝ} (upper : w ≤ ε) (wrongLower : z ≤ ε)
    (hw : |w - v| ≤ δ) (hz : |z - v| ≤ δ) : |v| ≤ ε + δ :=
  abs_le_of_opposite_diagonal_samples upper wrongLower hw hz
