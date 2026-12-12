import Mathlib

namespace Zeta23Arithmetic.Research.Step4Compression.S4

theorem defect_priced_scalar_bound (n d k H L V δ K J mr : ℝ)
    (_hn : 0 ≤ n) (_hd : 0 ≤ d) (_hk : 0 ≤ k) (h : n + k = d)
    (hl : d * (H - 2 * L) ≤ V + 2 * δ + k * K + J)
    (hs : V ≤ n * (H - mr + L)) :
    n * mr ≤ (2 * d + n) * L + 2 * δ + J + k * (K - H) := by
  subst d
  nlinarith only [hl, hs]

theorem star_of_defect_budget (n mr J B : ℝ) (hn : 0 < n)
    (h : n * mr ≤ J) (hJ : J ≤ n * B) : mr ≤ B :=
  by
  by_contra! hbad
  have hp := mul_pos hn (sub_pos.mpr hbad)
  nlinarith only [h.trans hJ, hp]

end Zeta23Arithmetic.Research.Step4Compression.S4
