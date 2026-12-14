import Mathlib

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
universe u

theorem nonzero_rows_of_nonempty_independent_family (W : Type u)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (n : ℕ) (y : Fin n → W) (hy : LinearIndependent ℂ y) (hn : 0 < n) :
    0 < Module.finrank ℂ W := by
  have h : n ≤ Module.finrank ℂ W := by simpa using hy.fintype_card_le_finrank
  exact hn.trans_le h

/-- J already includes 2δ; the local recombination price is not paid twice. -/
theorem aggregate_covolume_budget_cancel (n d k H L V δ Q g J mr : ℝ)
    (h : n + k = d)
    (hs : V + 2 * δ ≤ n * (H - mr + L) + J)
    (hl : d * (H - 2 * L) ≤ V + 2 * δ + Q + k * g) :
    n * mr ≤ (2 * d + n) * L + J + Q + k * g - k * H := by
  subst d
  nlinarith only [hs, hl]

theorem aggregate_covolume_budget_cancel_old_long (n d k H L V δ J mr : ℝ)
    (h : n + k = d)
    (hs : V + 2 * δ ≤ n * (H - mr + L) + J)
    (hl : d * (H - 3 * L) ≤ V + 2 * δ) :
    n * mr ≤ (3 * d + n) * L + J - k * H := by
  subst d
  nlinarith only [hs, hl]

theorem star_of_aggregate_budget (n mr J B : ℝ) (hn : 0 < n)
    (h : n * mr ≤ J) (hJ : J ≤ n * B) : mr ≤ B :=
  by
  by_contra! hbad
  have hp := mul_pos hn (sub_pos.mpr hbad)
  nlinarith only [h.trans hJ, hp]

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
