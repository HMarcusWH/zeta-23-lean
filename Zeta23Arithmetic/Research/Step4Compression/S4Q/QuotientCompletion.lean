import Mathlib

namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

theorem quotient_priced_scalar_bound (n d k H L V δ Q g mr : ℝ)
    (h : n + k = d)
    (hl : d * (H - 2 * L) ≤ V + 2 * δ + Q + k * g)
    (hs : V ≤ n * (H - mr + L)) :
    n * mr ≤ (2 * d + n) * L + 2 * δ + Q + k * g - k * H := by
  subst d
  nlinarith only [hl, hs]

end Zeta23Arithmetic.Research.Step4Compression.S4Q
