import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26StrongResidual

/-! General constant version of the pinned M26 signed-rate derivation.
Adapted from M26 and retained Alpöge / Claude / Anthropic arithmetic,
upstream lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache-2.0).
Candidate source only; no independence or compiler receipt. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem m50_paid_residual (P : Parameters) (D : Data P) (ε K : ℝ) (hK : 0 ≤ K)
    (hlog : D.logB=D.x^ε)
    (hthick : (towerDeg D.s:ℝ)/D.logB≤#D.thick)
    (ht : 0<(#D.thick:ℝ))
    (hpaid : D.m*D.remainder≤K*(D.logB*D.budget)) :
    primeError P.d P.N₀ D.x-primeError P.d P.N₀ D.x₁+
      (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 D.x₁≤
      (K*(P.N₀.totient:ℝ))*D.x^(-1/2+5*ε) := by
  have hx : 0<D.x := exp_pos _
  have hb : 0<D.logB := by rw [hlog]; positivity
  have hm : 0<(D.m:ℝ) := (exp_pos (D.logX/2)).trans_le D.m_mem.1
  have ha : 0<(D.a:ℝ) := Data.HasLogBound.pos D
  have htop : (#D.tops:ℝ)=towerDeg D.s := by simp [Data.tops,card_placeClass_eq]
  have hf : (D.f:ℝ)=(towerDeg D.s:ℝ)*P.N₀.totient := by
    exact_mod_cast (P.card_infinitePlace_E D.s)
  have hmHalf : D.x^(1/2:ℝ)≤(D.m:ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    change exp (log (exp D.logX)*(1/2:ℝ))≤(D.m:ℝ)
    rw [Real.log_exp,show D.logX*(1/2:ℝ)=D.logX/2 by ring]
    exact D.m_mem.1
  have hratio : (towerDeg D.s:ℝ)/#D.thick≤D.logB := by
    apply (div_le_iff₀ ht).mpr
    have hh := (div_le_iff₀ hb).mp hthick
    nlinarith only [hh]
  have hidentity :
      primeError P.d P.N₀ D.x-primeError P.d P.N₀ D.x₁+
        (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 D.x₁ =
        D.m*D.remainder/D.m/D.a/#D.thick := by
    rw [D.remainder_eq,htop]
    field_simp [hm.ne',ha.ne',ht.ne'] <;> ring
  have heq : (K*(D.logB*D.budget))/D.m/D.a/#D.thick =
      ((towerDeg D.s:ℝ)/#D.thick)*(K*(P.N₀.totient:ℝ))*D.logB^4/D.m := by
    change (K*(D.logB*((D.f:ℝ)*D.a*D.logB^3)))/D.m/D.a/#D.thick = _
    rw [hf]
    field_simp [hm.ne',ha.ne',ht.ne'] <;> ring
  have hnum : 0≤D.logB*(K*(P.N₀.totient:ℝ))*D.logB^4 := by positivity
  have hp4 : D.logB^4=D.x^(4*ε) := by
    rw [hlog,← Real.rpow_natCast,← Real.rpow_mul hx.le]
    congr 1 <;> ring
  calc
    _ = _ := hidentity
    _ ≤ (K*(D.logB*D.budget))/D.m/D.a/#D.thick :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hpaid hm.le) ha.le) ht.le
    _ = _ := heq
    _ ≤ D.logB*(K*(P.N₀.totient:ℝ))*D.logB^4/D.m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hratio (by positivity)) (by positivity)) hm.le
    _ ≤ D.logB*(K*(P.N₀.totient:ℝ))*D.logB^4/D.x^(1/2:ℝ) :=
      div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos hx _) hmHalf
    _ = (K*(P.N₀.totient:ℝ))*(D.x^ε*D.x^(4*ε)/D.x^(1/2:ℝ)) := by
      rw [hp4,hlog]; ring
    _ = _ := by
      rw [← Real.rpow_add hx,← Real.rpow_sub hx]
      congr 2 <;> ring

/-- The coefficient-dependent price before replacing A by log b. -/
theorem m50_paid_residual_exact (P : Parameters) (D : Data P) (K : ℝ)
    (ht : 0 < (#D.thick:ℝ))
    (hpaid : D.m * D.remainder ≤ K * (D.logB * D.budget)) :
    primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁ +
      (towerDeg D.s:ℝ)/#D.thick * primeError P.d 1 D.x₁ ≤
      ((towerDeg D.s:ℝ)/#D.thick) * (K * (P.N₀.totient:ℝ)) * D.logB^4 / D.m := by
  have hm : 0 < (D.m:ℝ) := (exp_pos (D.logX/2)).trans_le D.m_mem.1
  have ha : 0 < (D.a:ℝ) := Data.HasLogBound.pos D
  have htop : (#D.tops:ℝ) = towerDeg D.s := by simp [Data.tops,card_placeClass_eq]
  have hf : (D.f:ℝ) = (towerDeg D.s:ℝ)*P.N₀.totient := by
    exact_mod_cast (P.card_infinitePlace_E D.s)
  have hidentity :
      primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁ +
        (towerDeg D.s:ℝ)/#D.thick * primeError P.d 1 D.x₁ =
        D.m * D.remainder / D.m / D.a / #D.thick := by
    rw [D.remainder_eq,htop]
    field_simp [hm.ne',ha.ne',ht.ne'] <;> ring
  have heq : (K*(D.logB*D.budget))/D.m/D.a/#D.thick =
      ((towerDeg D.s:ℝ)/#D.thick)*(K*(P.N₀.totient:ℝ))*D.logB^4/D.m := by
    change (K*(D.logB*((D.f:ℝ)*D.a*D.logB^3)))/D.m/D.a/#D.thick = _
    rw [hf]
    field_simp [hm.ne',ha.ne',ht.ne'] <;> ring
  rw [hidentity, ← heq]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hpaid hm.le) ha.le) ht.le

end Zeta23Arithmetic.Research.Step4Compression.Continuation
