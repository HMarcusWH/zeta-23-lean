import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.Step4Compression.Common.Displacement

noncomputable section
open Zeta23.OPICATerminal Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5Prefix

/-- The final unbounded-fixed-order deduction. This is not a proof of
the prefix tradeoff; the actual inequalities must be supplied at every
selected fixed order. The common θ is chosen before the orders. -/
theorem rh_of_unbounded_fixed_order_confinement (θ : ℝ) (_hθ0 : 0≤θ) (hθ : θ<1)
    (hs : ∀ J : ℕ, ∃ j : ℕ, max 1 J≤j ∧
      displacement≤θ*displacement+1/(8*(j:ℝ))) : RiemannHypothesis := by
  apply displacement_zero_iff_stock_rh.mp
  apply le_antisymm ?_ displacement_nonneg
  by_contra hn
  have ha : 0<displacement := lt_of_not_ge hn
  have hg : 0<(1-θ)*displacement := mul_pos (sub_pos.mpr hθ) ha
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/(8*((1-θ)*displacement)))
  obtain ⟨j,hj,h⟩ := hs J
  have hJj : (J:ℝ)≤j := by exact_mod_cast (le_max_right 1 J).trans hj
  have hj0 : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have hprod := (div_lt_iff₀ (by positivity : 0<8*((1-θ)*displacement))).mp (hJ.trans_le hJj)
  have hsmall : 1/(8*(j:ℝ))<(1-θ)*displacement := (div_lt_iff₀ (by positivity)).2
    (by nlinarith only [hprod])
  nlinarith only [h,hsmall]

end Zeta23.Step4Compression.Native.S5Prefix
