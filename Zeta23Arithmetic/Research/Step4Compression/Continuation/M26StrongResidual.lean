import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26UniformRebase
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseReceivers

/-! New stronger source-rate receiver, adapted to the M25 twelve-L supply.
All arithmetic supply and analytic selection remain explicit premises.
Source remainder identity, scale and parameter construction retain Alpöge /
Claude / Anthropic attribution, upstream 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. Uncompiled candidates. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Exact source remainder, normalized uniformly, before selecting u. -/
theorem m26_paid_residual (P : Parameters) (D : Data P) (ε : ℝ)
    (hlog : D.logB=D.x^ε)
    (hthick : (towerDeg D.s:ℝ)/D.logB≤#D.thick)
    (ht : 0<(#D.thick:ℝ))
    (hpaid : D.m*D.remainder≤12*(D.logB*D.budget)) :
    primeError P.d P.N₀ D.x-primeError P.d P.N₀ D.x₁+
      (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 D.x₁≤
      (12*(P.N₀.totient:ℝ))*D.x^(-1/2+5*ε) := by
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
  have heq : (12*(D.logB*D.budget))/D.m/D.a/#D.thick =
      ((towerDeg D.s:ℝ)/#D.thick)*(12*(P.N₀.totient:ℝ))*D.logB^4/D.m := by
    change (12*(D.logB*((D.f:ℝ)*D.a*D.logB^3)))/D.m/D.a/#D.thick = _
    rw [hf]
    field_simp [hm.ne',ha.ne',ht.ne'] <;> ring
  have hnum : 0≤D.logB*(12*(P.N₀.totient:ℝ))*D.logB^4 := by positivity
  have hp4 : D.logB^4=D.x^(4*ε) := by
    rw [hlog,← Real.rpow_natCast,← Real.rpow_mul hx.le]
    congr 1 <;> ring
  calc
    _ = _ := hidentity
    _ ≤ (12*(D.logB*D.budget))/D.m/D.a/#D.thick :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hpaid hm.le) ha.le) ht.le
    _ = _ := heq
    _ ≤ D.logB*(12*(P.N₀.totient:ℝ))*D.logB^4/D.m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hratio (by positivity)) (by positivity)) hm.le
    _ ≤ D.logB*(12*(P.N₀.totient:ℝ))*D.logB^4/D.x^(1/2:ℝ) :=
      div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos hx _) hmHalf
    _ = (12*(P.N₀.totient:ℝ))*(D.x^ε*D.x^(4*ε)/D.x^(1/2:ℝ)) := by
      rw [hp4,hlog]; ring
    _ = _ := by
      rw [← Real.rpow_add hx,← Real.rpow_sub hx]
      congr 2 <;> ring

/-- The uniform residual with its exact coefficient and 5ε exponent. -/
theorem m26_balanced_at_epsilon (supply : TwelveRemainderSupply)
    (P : Parameters) (ε : ℝ) (hε : 0<ε) (hε1 : ε<1/100) :
    ∀ᶠ x : ℝ in atTop, 2≤x ∧ balancedResidualAt
      (primeError P.d P.N₀) (primeError P.d 1) (12*(P.N₀.totient:ℝ)) (5*ε) x := by
  filter_upwards [m26_first_scale_exists P ε hε hε1,eventually_ge_atTop (2:ℝ)] with x hx hx2
  obtain ⟨D,hDx,hlog,hthick,ht,hA,hwindow⟩ := hx
  have hX : log x=D.logX := by rw [← hDx]; exact Real.log_exp _
  have hT : (10^6:ℝ)*log x=1e6*D.logX := by rw [hX]; norm_num
  refine ⟨hx2,?_⟩
  unfold balancedResidualAt
  rw [hT]
  refine ⟨(towerDeg D.s:ℝ)/#D.thick,by positivity,hA,?_⟩
  intro u hu₁ hu₂
  let hv := hwindow u ⟨hu₁,hu₂⟩
  let D' := rebase D u hv
  have hlog' : D'.logB=D'.x^ε := by change D.logB=D.x^ε; rwa [hDx]
  have hp := m26_paid_residual P D' ε hlog' hthick ht (supply P D')
  change primeError P.d P.N₀ D.x-primeError P.d P.N₀ (exp u)+
    (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 (exp u)≤
      (12*(P.N₀.totient:ℝ))*D.x^(-1/2+5*ε) at hp
  rwa [hDx] at hp

/-- Literal cancellation of the same signed second-scale terms. -/
private theorem m26_signed_cancel (p q a B T : ℝ)
    (hfirst : p-q+a ≤ B) (hsecond : q-a ≤ T) : p ≤ B+T := by
  calc
    p = (p-q+a)+(q-a) := by ring
    _ ≤ B+T := add_le_add hfirst hsecond

/-- The original selector (or the independently qualified Gamma selector)
can now be applied without weakening the exponent. -/
theorem m26_upper_at_epsilon (selector : SignedSelector) (supply : TwelveRemainderSupply)
    (P : Parameters) (ε : ℝ) (hε : 0<ε) (hε1 : ε<1/100) :
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤
      (12*(P.N₀.totient:ℝ))*x^(-1/2+5*ε)+x^(-10^6:ℝ) := by
  have hwin := selector _ _ _ _
    (isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d 0).coprime_mul_right)
    (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left)
  have hT : Tendsto (fun x : ℝ=>(10^6:ℝ)*log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [m26_balanced_at_epsilon supply P ε hε hε1,hT.eventually hwin] with x hx hW
  obtain ⟨hx2,A,hA0,hA1,hall⟩ := hx
  obtain ⟨u,hu,hw⟩ := hW A ⟨hA0,hA1⟩
  have hfirst := hall u hu.1 hu.2
  have htail : exp (-((10^6:ℝ)*log x))=x^(-10^6:ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith : 0<x)]
    congr 1 <;> ring
  rw [htail] at hw
  exact m26_signed_cancel _ _ _ _ _ hfirst hw

/-- Fixed C and complete first-scale coverage for every requested s. -/
theorem m26_parameter_balanced_of_twelve (supply : TwelveRemainderSupply) :
    ParameterBalanced := by
  intro P s hs
  let ε : ℝ := min (s/12) (1/200)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε1 : ε<1/100 := by dsimp [ε]; linarith [min_le_right (s/12) (1/200:ℝ)]
  have hgap : 5 * ε ≤ s := by
    dsimp [ε]
    linarith [min_le_left (s/12) (1/200:ℝ), hs]
  let C : ℝ := 12*(P.N₀.totient:ℝ)
  have hC : 0<C := by
    have h := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne P.N₀))
    dsimp [C]; exact mul_pos (by norm_num) (by exact_mod_cast h)
  refine ⟨C,hC,?_⟩
  filter_upwards [m26_balanced_at_epsilon supply P ε hε hε1] with x hx
  obtain ⟨hx2,A,hA0,hA1,hall⟩ := hx
  refine ⟨hx2,A,hA0,hA1,fun u hu₁ hu₂=>?_⟩
  exact (hall u hu₁ hu₂).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hgap])) hC.le)

/-- Signed selection followed by strict exponent absorption; it does not
square a signed value or select an unrelated first scale. -/
theorem m26_parameter_tolerance_of_balanced (selector : SignedSelector)
    (supply : ParameterBalanced) (P : Parameters) (η : ℝ) (hη : 0<η) :
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤x^(-1/2+η) := by
  let s := η/2
  have hs : 0<s := by dsimp [s]; positivity
  obtain ⟨C,hC,hbal⟩ := supply P s hs
  have hwin := selector _ _ _ _
    (isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d 0).coprime_mul_right)
    (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left)
  have hT : Tendsto (fun x : ℝ=>(10^6:ℝ)*log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  obtain ⟨B,hB⟩ := eventual_strict_power_gap (-1/2+η) (-1/2+s) (C+1)
    (by dsimp [s]; linarith)
  filter_upwards [hbal,hT.eventually hwin,eventually_ge_atTop B] with x hx hW hxB
  obtain ⟨hx2,A,hA0,hA1,hall⟩ := hx
  obtain ⟨u,hu,hw⟩ := hW A ⟨hA0,hA1⟩
  have hfirst := hall u hu.1 hu.2
  have htail : exp (-((10^6:ℝ)*log x))≤x^(-1/2+s) := by
    rw [Real.rpow_def_of_pos (by linarith : 0<x)]
    apply Real.exp_le_exp.mpr
    have hl := Real.log_nonneg (by linarith : 1≤x)
    nlinarith only [hl,hs,mul_nonneg hl hs.le]
  have hpoint : primeError P.d P.N₀ x≤(C+1)*x^(-1/2+s) := by
    calc
      primeError P.d P.N₀ x ≤ C*x^(-1/2+s)+exp (-((10^6:ℝ)*log x)) :=
        m26_signed_cancel _ _ _ _ _ hfirst hw
      _ ≤ C*x^(-1/2+s)+x^(-1/2+s) :=
        add_le_add (le_refl (C*x^(-1/2+s))) htail
      _ = (C+1)*x^(-1/2+s) := by ring
  exact hpoint.trans (hB x hxB).le

end Zeta23Arithmetic.Research.Step4Compression.Continuation
