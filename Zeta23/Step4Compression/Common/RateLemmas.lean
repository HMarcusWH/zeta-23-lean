import Mathlib

namespace Zeta23.Step4Compression.Common
open Filter Real
open scoped Topology

/-- Fixed amplitude and strict exponent gap, for every sufficiently late
real horizon. No intersection of two cofinal sets is claimed. -/
theorem eventual_strict_power_gap (h κ C : ℝ) (hh : κ < h) :
    ∃ B : ℝ, ∀ x ≥ B, C * x ^ κ < x ^ h := by
  have hgap : 0 < h - κ := sub_pos.mpr hh
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hgap).eventually_ge_atTop (C + 1))
  refine ⟨max B 1, fun x hx => ?_⟩
  have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  have hc : C < x ^ (h - κ) := by
    have := hB x ((le_max_left _ _).trans hx)
    linarith
  calc
    C * x ^ κ < x ^ (h - κ) * x ^ κ :=
      mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hxpos _)
    _ = x ^ h := by rw [← Real.rpow_add hxpos, sub_add_cancel]

theorem cofinal_upper_le_eventual_lower_limit (f : ℝ → ℝ) (a b : ℝ)
    (hl : ∀ ε > 0, ∃ T : ℝ, ∀ x ≥ T, a - ε ≤ f x)
    (hu : ∀ ε > 0, ∀ T : ℝ, ∃ x ≥ T, f x ≤ b + ε) : a ≤ b := by
  by_contra hn
  have hg : 0 < a - b := by linarith
  obtain ⟨T, hT⟩ := hl ((a - b) / 3) (by linarith)
  obtain ⟨x, hx, hux⟩ := hu ((a - b) / 3) (by linarith) T
  have h := hT x hx
  linarith

theorem zero_of_strict_rate_contraction (a θ : ℝ) (ha : 0 ≤ a)
    (hθ : θ < 1) (h : a ≤ θ * a) : a = 0 := by
  by_contra hn
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hn)
  have hc : θ * a < 1 * a := mul_lt_mul_of_pos_right hθ hp
  linarith

end Zeta23.Step4Compression.Common
