import Mathlib.Analysis.Meromorphic.Order
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorPerronRectangle
import Zeta23Arithmetic.Research.Step4Compression.Continuation.CharacterZeroOccurrences

/-! Local residues and the finite contour formula for the arithmetic Perron
integrand, including zeros shared by different characters. -/

noncomputable section
open Asymptotics Complex DirichletCharacter Filter Set
open scoped Topology
open Zeta23.RHReference Zeta23.OPICATerminal.Weighted

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Subtracting the simple principal part leaves a bounded germ whenever
the scaled meromorphic function has a finite limit. This includes residue zero. -/
theorem meromorphic_sub_simplePole_bigO {F : ℂ → ℂ} {ρ a : ℂ} (hF : MeromorphicAt F ρ)
    (hlim : Tendsto (fun s => (s-ρ)*F s) (𝓝[≠] ρ) (𝓝 a)) :
    (fun s => F s - a / (s-ρ)) =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
  let G := Function.update (fun s => (s-ρ)*F s) ρ a
  have hm : MeromorphicAt (fun s => (s-ρ)*F s) ρ :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt.mul hF
  have hc : ContinuousAt G ρ := by
    change ContinuousAt (Function.update _ _ _) _
    rw [continuousAt_update_same]
    exact hlim
  have ha := (hm.update ρ a).analyticAt hc
  have ht := hasDerivAt_iff_tendsto_slope.mp ha.differentiableAt.hasDerivAt
  have hr : Tendsto (fun s => F s - a / (s-ρ)) (𝓝[≠] ρ) (𝓝 (deriv G ρ)) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ ρ := hs
    simp only [slope_fun_def_field, Function.update_of_ne hs', Function.update_self]
    field_simp [sub_ne_zero.mpr hs']
  exact hr.isBigO_one ℂ

/-- The arithmetic Perron integrand has its own meromorphic continuation on the
complex plane at each positive cutoff. -/
theorem primeErrorPerron_meromorphicAt (d M : ℕ) [Fact d.Prime] [NeZero M]
    {x : ℝ} (hx : 0 < x) (ρ : ℂ) : MeromorphicAt (primeErrorPerronIntegrand d M x) ρ := by
  have hL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
      MeromorphicAt (logDeriv (entireL χ)) ρ := (analyticAt_entireL χ ρ).meromorphicAt.logDeriv
  have hmean : MeromorphicAt (logDerivMean d M) ρ := by
    unfold logDerivMean
    exact ((MeromorphicAt.fun_sum fun ξ _ => (hL (quadTwist ξ d)).sub (hL ξ)).sub
      (MeromorphicAt.const _ _)).div (MeromorphicAt.const _ _)
  have hpow : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (z-1)) ρ := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
    exact analyticAt_cexp.comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  have hs : MeromorphicAt (fun s : ℂ => s-1) ρ := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hseries : MeromorphicAt (primeErrorPerronSeries d M) ρ :=
    ((((MeromorphicAt.const _ _).div hs).div (MeromorphicAt.const _ _)).add hmean).add (MeromorphicAt.const _ _)
  have hK : MeromorphicAt perronRampTransform ρ := (MeromorphicAt.const _ _).div ((MeromorphicAt.id _).mul hs)
  exact hseries.mul (hK.mul hpow.meromorphicAt)

/-- At every site away from zero and one the principal coefficient is the
signed sum of the actual character orders, multiplied by the power kernel. -/
theorem primeErrorPerron_zero_residue (d : Nat.Primes) {x : ℝ} (hx : 0 < x)
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    (fun s => primeErrorPerronIntegrand d 18480 x s -
      (weightedResidue d ρ * (x : ℂ) ^ (ρ-1)) / (s-ρ)) =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
  let M := 18480
  let Φ : ℂ := (Nat.totient M : ℂ)
  let a := fun χ : DirichletCharacter ℂ M =>
    (analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) ρ : ℂ) -
    (analyticOrderNatAt (entireL χ) ρ : ℂ)
  have hL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
      Tendsto (fun s => (s-ρ)*logDeriv (entireL χ) s) (𝓝[≠] ρ)
        (𝓝 (analyticOrderNatAt (entireL χ) ρ : ℂ)) := by
    simpa only [add_zero] using (tendsto_sub_mul_logDeriv_entireL (s := ρ) χ).2
  have hsum := tendsto_finsetSum (Finset.univ : Finset (DirichletCharacter ℂ M))
    fun χ _ => (hL (quadTwist χ (d:ℕ))).sub (hL χ)
  have hdist : Tendsto (fun s : ℂ => s-ρ) (𝓝[≠] ρ) (𝓝 0) := by
    simpa using ((continuousAt_id : ContinuousAt (fun z : ℂ => z) ρ).tendsto.sub_const ρ).mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ))
  have hp : ContinuousAt (fun s : ℂ => (1 / (s-1)) / Φ) ρ :=
    (continuousAt_const.div (continuousAt_id.sub_const 1) (sub_ne_zero.mpr hρ1)).div_const _
  have hseries : Tendsto (fun s => (s-ρ)*primeErrorPerronSeries d M s) (𝓝[≠] ρ)
      (𝓝 ((∑ χ, a χ) / Φ)) := by
    have ht := (hdist.mul (hp.tendsto.mono_left nhdsWithin_le_nhds)).add (hsum.div_const Φ)
    simp only [zero_mul,zero_add] at ht
    apply ht.congr'
    filter_upwards with s
    unfold primeErrorPerronSeries logDerivMean
    simp_rw [← mul_sub]
    rw [← Finset.mul_sum]
    dsimp only [Φ]
    ring
  have hK : ContinuousAt perronRampTransform ρ :=
    continuousAt_const.div (continuousAt_id.mul (continuousAt_id.sub_const 1)) (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1))
  have hpow : ContinuousAt (fun s : ℂ => (x : ℂ) ^ (s-1)) ρ := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
    fun_prop
  apply meromorphic_sub_simplePole_bigO (primeErrorPerron_meromorphicAt d 18480 hx ρ)
  have ht := hseries.mul ((hK.mul hpow).tendsto.mono_left nhdsWithin_le_nhds)
  have he : ((∑ χ, a χ) / Φ) * (perronRampTransform ρ * (x : ℂ) ^ (ρ-1)) =
      weightedResidue d ρ * (x : ℂ) ^ (ρ-1) := by
    unfold weightedResidue perronRampTransform
    have hf : (∑ χ, a χ) = -(∑ χ : DirichletCharacter ℂ M,
        ((analyticOrderNatAt (entireL χ) ρ : ℂ) - (analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) ρ : ℂ))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => neg_sub _ _ |>.symm
    rw [hf, show ρ*(1-ρ) = -(ρ*(ρ-1)) by ring]
    simp only [M, Φ, div_eq_mul_inv, inv_neg]
    ring
  simp only [Pi.mul_apply] at ht
  rw [he] at ht
  simpa only [primeErrorPerronIntegrand, mul_assoc] using ht

/-- A location supporting some zero before summing the signed multiplicities. -/
def primeErrorZeroSite (d : Nat.Primes) (ρ : ℂ) : Prop :=
  ∃ χ : DirichletCharacter ℂ 18480, entireL χ ρ = 0 ∨ entireL (quadTwist χ (d:ℕ)) ρ = 0

/-- All the arithmetic zero sites in a finite contour are enumerated, including
those whose signed residue is zero. -/
def primeErrorRectangleSites (d : Nat.Primes) (z w : ℂ) (hOne : Rectangle z w ∈ 𝓝 (1:ℂ)) : Finset ℂ := by
  classical
  have hχ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
      (Rectangle z w ∩ (entireL χ) ⁻¹' {0}).Finite :=
    Zeta23.Analytic.finite_zeros_rectangle (fun s _ => analyticAt_entireL χ s)
      (mem_of_mem_nhds hOne) (entireL_ne_zero χ (by simp))
  let Z := Rectangle z w ∩ {ρ | primeErrorZeroSite d ρ}
  have h : Z.Finite := by
    refine (Set.finite_iUnion (fun χ : DirichletCharacter ℂ 18480 =>
      (hχ χ).union (hχ (quadTwist χ (d:ℕ))))).subset ?_
    rintro ρ ⟨hr,χ,hz⟩
    refine Set.mem_iUnion.mpr ⟨χ, ?_⟩
    rcases hz with h | h
    · exact Or.inl ⟨hr,h⟩
    · exact Or.inr ⟨hr,h⟩
  exact h.toFinset

@[simp] theorem mem_primeErrorRectangleSites (d : Nat.Primes) {z w ρ : ℂ}
    {hOne : Rectangle z w ∈ 𝓝 (1:ℂ)} :
    ρ ∈ primeErrorRectangleSites d z w hOne ↔ ρ ∈ Rectangle z w ∧ primeErrorZeroSite d ρ := by
  classical
  exact Set.Finite.mem_toFinset _

/-- The normalized boundary integral equals the arithmetic centering and the
sum of all signed zero residues. Only the contour itself must avoid zeros. -/
theorem primeErrorPerron_rectangle_eq_zero_sum (d : Nat.Primes) {x : ℝ} (hx : 0 < x)
    {z w : ℂ} (hleft : 0 < z.re) (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hOne : Rectangle z w ∈ 𝓝 (1:ℂ))
    (hborder : ∀ s ∈ RectangleBorder z w, ¬ primeErrorZeroSite d s) :
    RectangleIntegral' (primeErrorPerronIntegrand d 18480 x) z w =
      ((Real.log x : ℂ) / (Nat.totient 18480 : ℂ) + logDerivMean d 18480 1) +
        ∑ ρ ∈ primeErrorRectangleSites d z w hOne, weightedResidue d ρ * (x : ℂ) ^ (ρ-1) := by
  classical
  let Z := primeErrorRectangleSites d z w hOne
  let C := (Real.log x : ℂ) / (Nat.totient 18480 : ℂ) + logDerivMean d 18480 1
  let a := fun ρ : ℂ => weightedResidue d ρ * (x : ℂ) ^ (ρ-1)
  let A := fun ρ : ℂ => if ρ = 1 then C else a ρ
  let D := fun s : ℂ => (Nat.totient 18480 : ℂ)⁻¹ / (s-1)^2
  let F := primeErrorPerronIntegrand d 18480 x
  have h1Z : (1:ℂ) ∉ Z := by
    intro h
    obtain ⟨χ, hb | ht⟩ := ((mem_primeErrorRectangleSites d).mp h).2
    · exact entireL_ne_zero χ (by simp) hb
    · exact entireL_ne_zero _ (by simp) ht
  have hZint (ρ : ℂ) (hρ : ρ ∈ Z) : Rectangle z w ∈ 𝓝 ρ := by
    obtain ⟨⟨h1,h2⟩, hsite⟩ := (mem_primeErrorRectangleSites d).mp hρ
    have hB : ρ ∉ RectangleBorder z w := fun h => hborder ρ h hsite
    have h1' : z.re ≤ ρ.re ∧ ρ.re ≤ w.re := by simpa [uIcc_of_le hre] using h1
    have h2' : z.im ≤ ρ.im ∧ ρ.im ≤ w.im := by simpa [uIcc_of_le him] using h2
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, not_or] at hB
    obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hB
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hre, uIoo_of_le him]
    exact ⟨⟨lt_of_le_of_ne h1'.1 (fun h => hb2 ⟨h.symm,h2⟩), lt_of_le_of_ne h1'.2 (fun h => hb4 ⟨h,h2⟩)⟩,
      ⟨lt_of_le_of_ne h2'.1 (fun h => hb1 ⟨h1,h.symm⟩), lt_of_le_of_ne h2'.2 (fun h => hb3 ⟨h1,h⟩)⟩⟩
  have interior (ρ : ℂ) (hρ : ρ ∈ insert 1 Z) : Rectangle z w ∈ 𝓝 ρ := by
    rcases Finset.mem_insert.mp hρ with rfl | hz
    exacts [hOne, hZint _ hz]
  have hs0 (s : ℂ) (hs : s ∈ Rectangle z w) : s ≠ 0 := by
    have h := hs.1
    rw [uIcc_of_le hre] at h
    intro he
    simpa [he] using hleft.trans_le h.1
  have hD (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ D s :=
    (differentiableAt_const (Nat.totient 18480 : ℂ)⁻¹).div
      (show DifferentiableAt ℂ (fun u : ℂ => (u-1)^2) s from (differentiableAt_id.sub_const 1).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr hs))
  have hH : HolomorphicOn (F-D) (Rectangle z w \ (↑(insert 1 Z) : Set ℂ)) := by
    intro s hs
    have hn : s ∉ insert 1 Z := hs.2
    have hs1 : s ≠ 1 := fun h => hn (h ▸ Finset.mem_insert_self _ _)
    have hsite : ¬ primeErrorZeroSite d s := fun h => hn (Finset.mem_insert_of_mem
      ((mem_primeErrorRectangleSites d).mpr ⟨hs.1,h⟩))
    have hL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn : entireL χ s ≠ 0) :
        AnalyticAt ℂ (logDeriv (entireL χ)) s :=
      (analyticAt_entireL χ s).deriv.div (analyticAt_entireL χ s) hn
    have hm : AnalyticAt ℂ (logDerivMean d 18480) s := by
      unfold logDerivMean
      exact ((Finset.analyticAt_fun_sum _ fun χ _ =>
        (hL _ fun h => hsite ⟨χ,Or.inr h⟩).sub (hL _ fun h => hsite ⟨χ,Or.inl h⟩)).sub analyticAt_const).div_const
    have hpow : AnalyticAt ℂ (fun u : ℂ => (x : ℂ) ^ (u-1)) s := by
      simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
      exact analyticAt_cexp.comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
    have hsub : AnalyticAt ℂ (fun u : ℂ => u-1) s := analyticAt_id.sub analyticAt_const
    have hseries : AnalyticAt ℂ (primeErrorPerronSeries d 18480) s :=
      (((analyticAt_const.div hsub (sub_ne_zero.mpr hs1)).div_const).add hm).add analyticAt_const
    have hK : AnalyticAt ℂ perronRampTransform s :=
      analyticAt_const.div (analyticAt_id.mul hsub) (mul_ne_zero (hs0 _ hs.1) (sub_ne_zero.mpr hs1))
    exact ((hseries.mul (hK.mul hpow)).differentiableAt.sub (hD s hs1)).differentiableWithinAt
  have hR := Zeta23.Analytic.residueTheorem_finset (f := F-D) hre him (insert 1 Z) A interior hH (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpZ
    · have hA : A 1 = C := by simp [A]
      change (fun s => F s - D s - A 1 / (s-1)) =O[𝓝[≠] (1:ℂ)] (1 : ℂ → ℂ)
      rw [hA]
      exact primeErrorPerron_sub_double_residue_bigO d 18480 hx
    · have hp1 : p ≠ 1 := fun h => h1Z (h ▸ hpZ)
      have hr := primeErrorPerron_zero_residue d hx (hs0 _ ((mem_primeErrorRectangleSites d).mp hpZ).1) hp1
      have hh := hr.sub ((hD p hp1).continuousAt.isBigO.mono nhdsWithin_le_nhds)
      convert hh using 1
      ext s
      simp only [A, ite_eq_right hp1, a, Pi.sub_apply, F]
      ring)
  have hDi : RectangleBorderIntegrable D z w :=
    HolomorphicOn.rectangleBorderIntegrable' (fun s hs => (hD s (show s ≠ 1 from hs.2)).differentiableWithinAt) hOne
  have hFi : RectangleBorderIntegrable (F-D) z w := by
    apply ContinuousOn.rectangleBorder_integrable
    apply hH.continuousOn.mono
    intro s hs
    refine ⟨rectangleBorder_subset_rectangle _ _ hs, ?_⟩
    intro hm
    rcases Finset.mem_insert.mp hm with he | hZ
    · exact not_mem_rectangleBorder_of_rectangle_mem_nhds hOne (he ▸ hs)
    · exact hborder s hs ((mem_primeErrorRectangleSites d).mp hZ).2
  have hDouble : RectangleIntegral' D z w = 0 := rectangleIntegral_doublePole_zero (Nat.totient 18480 : ℂ)⁻¹
    (not_mem_rectangleBorder_of_rectangle_mem_nhds hOne)
  have hSplit : RectangleIntegral' F z w = RectangleIntegral' (F-D) z w + RectangleIntegral' D z w := by
    conv_lhs => rw [show F = (F-D)+D by abel]
    unfold RectangleIntegral'
    rw [RectangleBorderIntegrable.add hFi hDi, smul_add]
  rw [hDouble,add_zero,hR,Finset.sum_insert h1Z] at hSplit
  have hsum : ∑ ρ ∈ Z, A ρ = ∑ ρ ∈ Z, a ρ := Finset.sum_congr rfl fun ρ hρ => by
    simp [A, show ρ ≠ 1 from fun he => h1Z (he ▸ hρ)]
  simpa only [hsum,A,ite_true] using hSplit

end Zeta23Arithmetic.Research.Step4Compression.Continuation
