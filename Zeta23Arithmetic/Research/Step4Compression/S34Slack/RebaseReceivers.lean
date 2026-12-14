/-
The exact remainder identity and admissible-data rebase follow the source
Alpöge / Claude / Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. The final parameter price is proved with paid real exponent σ,
not the historical star or arithmetic upper.
-/
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RelaxedScaleBalance
import Zeta23Arithmetic.Research.Step4Compression.S34.JointCompletion
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.WindowReceivers

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

theorem paid_power_of_relaxed_aggregate
    (P : Parameters) (D : Data P) (σ : ℝ) (hσ : 0≤σ)
    (h : RelaxedAggregateReceipt D σ) :
    D.m*D.remainder≤D.logB^2*D.budget*D.x^σ := by
  obtain ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hs,hfull,hbudget⟩ := h
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hk' : (n:ℝ)+k=D.rowDim := by exact_mod_cast hk
  have hlow := lower_of_height_receipt D V δ (Q+k*g)
    (full_quotient_height_receipt P D n k y V δ Q g hfull)
  have hl : (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+Q+k*g := by
    linarith only [hlow]
  have hb := S34Plus.aggregate_covolume_budget_cancel n D.rowDim k D.mainHeight
    (D.logB*D.budget) V δ Q g J (D.m*D.remainder) hk' hs hl
  exact le_of_mul_le_mul_left (hb.trans hbudget) hn'

/-- The actual prime-error remainder at the first scale is recovered from
the same admissible rebased Data. The second-scale error is signed. No
absolute or squared-error claim is used in this estimate. -/
theorem rebased_remainder_power_rate
    (P : Parameters) (D : Data P) (ε σ : ℝ)
    (_hε : 0<ε) (_hσ : 0≤σ)
    (hlog : D.logB=D.x^ε) (hthick : (towerDeg D.s:ℝ)/D.logB≤#D.thick)
    (ha : 0<(D.a:ℝ)) (ht : 0<(#D.thick:ℝ))
    (hpaid : D.m*D.remainder≤D.logB^2*D.budget*D.x^σ)
    (hw : primeError P.d P.N₀ D.x₁-(towerDeg D.s:ℝ)/#D.thick*
      primeError P.d 1 D.x₁≤exp (-(1e6*D.logX))) :
    primeError P.d P.N₀ D.x≤
      (P.N₀.totient:ℝ)*D.x^(-1/2+6*ε+σ)+D.x^(-10^6:ℝ) := by
  have hx : 0<D.x := exp_pos _
  have hb : 0<D.logB := by rw [hlog]; positivity
  have hm : 0<(D.m:ℝ) := (exp_pos (D.logX/2)).trans_le D.m_mem.1
  have htop : (#D.tops:ℝ)=towerDeg D.s := by
    simp [Data.tops,card_placeClass_eq]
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
      primeError P.d P.N₀ D.x = D.m*D.remainder/D.m/D.a/#D.thick+
        (primeError P.d P.N₀ D.x₁-(towerDeg D.s:ℝ)/#D.thick*
          primeError P.d 1 D.x₁) := by
    rw [D.remainder_eq,htop]
    field_simp [hm.ne',ha.ne',ht.ne'] <;> ring
  have hbound :
      (D.logB^2*D.budget*D.x^σ)/D.m/D.a/#D.thick≤
        (P.N₀.totient:ℝ)*D.x^(-1/2+6*ε+σ) := by
    have heq : (D.logB^2*D.budget*D.x^σ)/D.m/D.a/#D.thick =
        ((towerDeg D.s:ℝ)/#D.thick)*(P.N₀.totient:ℝ)*
          (D.logB^5*D.x^σ)/D.m := by
      change (D.logB^2*((D.f:ℝ)*D.a*D.logB^3)*D.x^σ)/D.m/D.a/#D.thick = _
      rw [hf]
      field_simp [hm.ne',ha.ne',ht.ne'] <;> ring
    have hpow5 : D.logB^5=D.x^(5*ε) := by
      rw [hlog,← Real.rpow_natCast,← Real.rpow_mul hx.le]
      congr 1; ring
    have hnum : 0≤D.logB*(P.N₀.totient:ℝ)*(D.logB^5*D.x^σ) := by positivity
    calc
      _ = _ := heq
      _ ≤ D.logB*(P.N₀.totient:ℝ)*(D.logB^5*D.x^σ)/D.m :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)) (by positivity)) hm.le
      _ ≤ D.logB*(P.N₀.totient:ℝ)*(D.logB^5*D.x^σ)/D.x^(1/2:ℝ) :=
        div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos hx _) hmHalf
      _ = (P.N₀.totient:ℝ)*(D.x^ε*D.x^(5*ε)*D.x^σ/D.x^(1/2:ℝ)) := by
        rw [hpow5,hlog]; ring
      _ = _ := by
        rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_sub hx]
        congr 2; ring
  have htail : exp (-(1e6*D.logX))=D.x^(-10^6:ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    change exp (-(1e6*D.logX))=exp (log (exp D.logX)*(-10^6:ℝ))
    rw [Real.log_exp]
    congr 1; ring
  have hscaled := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hpaid hm.le) ha.le) ht.le
  rw [hidentity,← htail]
  linarith only [hscaled,hbound,hw]

/-- Selector independent source rebase. The full relaxed receipt is
available on the same initial data for each admissible second scale;
in particular it cannot be selected by moving the prime or first scale. -/
theorem relaxed_upper_of_selector
    (selector : SignedSelector) (P : Parameters) (ε σ : ℝ)
    (hε : 0<ε) (hσ : 0≤σ)
    (hs : ∀ᶠ x : ℝ in atTop,RelaxedAtScale P ε σ x) :
    ∀ᶠ x : ℝ in atTop,primeError P.d P.N₀ x≤
      (P.N₀.totient:ℝ)*x^(-1/2+6*ε+σ)+x^(-10^6:ℝ) := by
  have hwin := selector _ _ _ _
    (isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d 0).coprime_mul_right)
    (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left)
  have hT : Tendsto (fun x : ℝ=>1e6*log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hs,hT.eventually hwin] with x hx hW
  obtain ⟨D,hDx,hlog,hthick,ht,hratio,hrebase⟩ := hx
  have hX : log x=D.logX := by rw [← hDx]; exact Real.log_exp _
  rw [hX] at hW
  have hratio0 : 0≤(towerDeg D.s:ℝ)/#D.thick := by positivity
  obtain ⟨u,hu,hw⟩ := hW _ ⟨hratio0,hratio⟩
  obtain ⟨hscale,hreceipt⟩ := hrebase u hu
  let D' := rebase D u hscale
  have hpaid := paid_power_of_relaxed_aggregate P D' σ hσ hreceipt
  have ha : 0<(D'.a:ℝ) := Data.HasLogBound.pos D'
  have hlog' : D'.logB=D'.x^ε := by
    change D.logB=D.x^ε
    rwa [hDx]
  have hres := rebased_remainder_power_rate P D' ε σ hε hσ hlog'
    hthick ha ht hpaid (by simpa only [D',rebase,Data.x₁] using hw)
  change primeError P.d P.N₀ D.x≤
    (P.N₀.totient:ℝ)*D.x^(-1/2+6*ε+σ)+D.x^(-10^6:ℝ) at hres
  rwa [hDx] at hres

theorem rh_of_relaxed_power_supplier_of_selector
    (selector : SignedSelector)
    (hs : independent_slack_or_balanced_supplier_relaxed_power_target) :
    RiemannHypothesis := by
  apply Zeta23.Step4Compression.Weighted.rh_of_principal_upper_family
  apply Zeta23.Step4Compression.Weighted.principal_upper_family_of_parameter_upper_of_tolerance
  intro d hd η hη
  have hmod : (d:ℕ)%18480=9239 := by
    have hm : (d:ℕ) ≡ 9239 [MOD 18480] :=
      (ZMod.natCast_eq_natCast_iff (d:ℕ) 9239 18480).1 hd
    simpa [Nat.ModEq] using hm
  let P : Parameters := ⟨18480,d,dvd_refl _,d.2,by constructor <;> omega⟩
  have hP : AllowedPrime (⟨P.d,P.d_prime⟩:Nat.Primes) := by
    have he : (⟨P.d,P.d_prime⟩ : Nat.Primes) = d := by
      apply Subtype.ext
      rfl
    exact Eq.mpr (congrArg AllowedPrime he) hd
  obtain ⟨ε,σ,hε,hε1,hσ,hgap,hx⟩ := hs P rfl hP η hη
  have hu := relaxed_upper_of_selector selector P ε σ hε hσ hx
  exact eventual_upper_of_strict_exponent_slack
    (fun x=>primeError P.d P.N₀ x) P.N₀.totient ε σ η
    (Nat.cast_nonneg _) hε hε1 hσ hη hgap hu

theorem rh_of_relaxed_power_supplier
    (hs : independent_slack_or_balanced_supplier_relaxed_power_target) :
    RiemannHypothesis :=
  rh_of_relaxed_power_supplier_of_selector
    Zeta23.Step4Compression.Analytic.GWIN.exists_window_sub_mul_le_gamma hs

theorem rh_of_relaxed_power_supplier_retained_window
    (hs : independent_slack_or_balanced_supplier_relaxed_power_target) :
    RiemannHypothesis :=
  rh_of_relaxed_power_supplier_of_selector retained_selector hs

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
