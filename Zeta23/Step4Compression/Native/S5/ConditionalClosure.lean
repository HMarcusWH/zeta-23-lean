import Zeta23.Step4Compression.Native.S5.QuotientL1
import Zeta23.Step4Compression.Common.Displacement
import Zeta23.Step4Compression.Common.RateLemmas

noncomputable section
open Set Filter Real
open scoped Topology
open Zeta23.OPICATerminal Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5

/-- Conditional endpoint at the exact rate interface. It is deliberately
not a proof of the rate. -/
theorem rh_of_long_mobius_strict_contraction (j : ℕ) (θ : ℝ)
    (_hj : 1≤j) (_hθ0 : 0≤θ) (hθ : θ<1)
    (hRate : Tendsto (fun X=>log (1+longStandard j X)/log X) atTop (𝓝 displacement))
    (hS : S5Contract j θ) : RiemannHypothesis := by
  apply displacement_zero_iff_stock_rh.mp
  apply zero_of_strict_rate_contraction displacement θ displacement_nonneg hθ
  by_contra hn
  have hg : 0<displacement-θ*displacement := by linarith
  let ε := (displacement-θ*displacement)/3
  have hε : 0<ε := by dsimp [ε]; linarith
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hRate.eventually (Ioi_mem_nhds
    (show displacement-ε<displacement by linarith)))
  obtain ⟨X,hX,_,hu⟩ := hS ε hε B
  have hl := hB X hX
  change displacement-ε<log (1+longStandard j X)/log X at hl
  dsimp [ε] at hl hu
  linarith

theorem rh_of_long_mobius_cofinal_subpower (j : ℕ) (hj : 1≤j)
    (hRate : Tendsto (fun X=>log (1+longStandard j X)/log X) atTop (𝓝 displacement))
    (hS : S5Abs j) : RiemannHypothesis := by
  apply rh_of_long_mobius_strict_contraction j 0 hj (by norm_num) (by norm_num) hRate
  intro ε hε B
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  obtain ⟨X,hXB,hXadm,hu⟩ := hS δ hδ (max B (exp (max 1 (2*log 2/ε))))
  have hX0 : 0<X := (Real.exp_pos _).trans_le hXadm.1
  have hlog : max 1 (2*log 2/ε)≤log X := by
    have h := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hXB)
    simpa using h
  have hlog0 : 0<log X := by linarith [(le_max_left (1:ℝ) (2*log 2/ε)).trans hlog]
  have hX1 : 1≤X := by
    have := Real.exp_le_exp.mpr hlog0.le
    simpa [Real.exp_log hX0] using this
  have hp : 1≤X^δ := by
    rw [← Real.rpow_zero X]
    exact Real.rpow_le_rpow_of_exponent_le hX1 hδ.le
  have hle : 1+longStandard j X≤2*X^δ := by linarith
  have hD : 0≤longStandard j X := (quotient_l1_nonneg_and_approx j X _).1
  have h := Real.log_le_log (by linarith : 0<1+longStandard j X) hle
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX0 _).ne',
    Real.log_rpow hX0] at h
  refine ⟨X,(le_max_left _ _).trans hXB,hXadm,?_⟩
  apply (div_le_iff₀ hlog0).2
  have hl := (div_le_iff₀ hε).mp ((le_max_right (1:ℝ) (2*log 2/ε)).trans hlog)
  dsimp [δ] at h
  nlinarith only [h,hl]

end Zeta23.Step4Compression.Native.S5
