import Zeta23.Step4Compression.Analytic.Perron.ReflectedCharacterLine
import Zeta23.Step4Compression.Analytic.Perron.SeparatedPartialFractions

/-! Simultaneous horizontal growth for every character whose zeros avoid the
chosen absolute ordinates. Primitive duals use the same ordinates by reflection. -/
noncomputable section
open Real Complex Set Filter MeasureTheory DirichletCharacter Finset
open scoped Topology
open Zeta23.ThmE
namespace Zeta23.Step4Compression.Analytic.Perron

private theorem primitive_landau {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 6≤|t| → ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) | χ.LFunction ρ = 0}) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ C*Real.log ((q:ℝ)*(|t|+3)) ∧
      ∀ s ∈ Metric.closedBall (2 + t*I) (3/2), χ.LFunction s ≠ 0 →
        ‖logDeriv χ.LFunction s - ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ)/(s-ρ)‖ ≤ C*Real.log ((q:ℝ)*(|t|+3)) := by
  rcases eq_or_ne q 1 with rfl|hq
  · simpa only [LFunction_modOne_eq,Nat.cast_one,one_mul] using Zeta23.WeilEF.zeta_logDeriv_partial_fraction
  · exact L_logDeriv_partial_fraction (ne_one_of_primitive (show 1<q by have := NeZero.pos q; omega) hp)

private theorem selected_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {B : ℝ} (hB : 1≤B) (T : ℕ → ℝ) (hT : ∀ n, 6≤T n)
    (far : ∀ n (z:ℂ), 0<z.re → z.re<1 → χ.LFunction z=0 → 1/(B*Real.sqrt (T n)) ≤ |T n-abs z.im|) :
    ∃ K : ℝ, 0<K ∧ ∀ n (s:ℂ), |s.im|=T n → 1/2≤s.re → s.re≤2 →
      χ.LFunction s≠0 ∧ ‖logDeriv χ.LFunction s‖ ≤ K*T n := by
  obtain ⟨C,hC,pf⟩ := primitive_landau χ hp
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have := Real.log_nonneg hq
  refine ⟨(1+B)*(4*C*(Real.log q+1)),by positivity,fun n s h hl hh => ?_⟩
  apply separated_partial_fraction hC.le hq hB (hT n) pf _ h hl hh
  intro z hz hn he
  refine far n z hz ?_ he
  by_contra! h
  exact LFunction_ne_zero_of_one_le_re χ (.inr hn) h he

theorem primitive_selected_horizontals {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {B : ℝ} (hB : 1≤B) (T : ℕ → ℝ) (hT : ∀ n, 6≤T n)
    (far : ∀ n (z:ℂ), 0<z.re → z.re<1 → χ.LFunction z=0 → 1/(B*Real.sqrt (T n)) ≤ |T n-abs z.im|) :
    ∃ K : ℝ, 0<K ∧ ∀ n (s:ℂ), |s.im|=T n → 1/16≤s.re → s.re≤2 →
      χ.LFunction s≠0 ∧ ‖logDeriv χ.LFunction s‖ ≤ K*T n := by
  have hpI : (χ⁻¹).IsPrimitive := isPrimitive_inv hp
  have farI (n : ℕ) (z : ℂ) (h0 : 0<z.re) (h1 : z.re<1) (hz : (χ⁻¹).LFunction z=0) :
      1/(B*Real.sqrt (T n)) ≤ |T n-abs z.im| := by
    have hz' : χ.LFunction (1-z)=0 := by
      by_contra hn
      have hh := primitive_raw_reflection χ⁻¹ hpI h0 h1 (by simpa only [inv_inv] using hn)
      exact hh.1 hz
    simpa using far n (1-z) (by simp; linarith) (by simp; linarith) hz'
  obtain ⟨K,hK,hh⟩ := selected_right χ hp hB T hT far
  obtain ⟨L,hL,hi⟩ := selected_right χ⁻¹ hpI hB T hT farI
  obtain ⟨A,hA,h1⟩ := arch_logDeriv_inner_strip χ
  obtain ⟨D,hD,h2⟩ := arch_logDeriv_inner_strip χ⁻¹
  refine ⟨K+L+2*(A+D),by positivity,fun n s him hlo hhi => ?_⟩
  have ht := hT n
  rcases le_or_gt (1/2:ℝ) s.re with h|h
  · obtain ⟨hn,hb⟩ := hh n s him h hhi
    exact ⟨hn,hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩
  let z := 1-s
  have hz : z.re=1-s.re := by simp [z]
  have hi' : |z.im|=T n := by simpa [z] using him
  obtain ⟨hn,hb⟩ := hi n z hi' (by linarith) (by linarith)
  obtain ⟨hne,e⟩ := primitive_raw_reflection χ hp (by linarith) (by linarith) hn
  have hs := h1 s (by linarith) (by linarith) (by rwa [him])
  have hs' := h2 z (by linarith) (by linarith) (by rwa [hi'])
  rw [him] at hs
  rw [hi'] at hs'
  have hl : Real.log (T n+3) ≤ 2*T n := by
    linarith [Real.log_le_sub_one_of_pos (show 0<T n+3 by linarith)]
  refine ⟨hne,?_⟩
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  change ‖logDeriv (characterArchFactor χ⁻¹) z + logDeriv (χ⁻¹).LFunction z‖ + _ ≤ _
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  nlinarith only [hb,hs,hs',mul_le_mul_of_nonneg_left hl hA.le,mul_le_mul_of_nonneg_left hl hD.le,
    mul_nonneg hK.le (show 0≤T n by linarith)]

theorem character_selected_horizontals {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {B : ℝ} (hB : 1≤B) (T : ℕ → ℝ) (hT : ∀ n, 6≤T n)
    (far : ∀ n (z:ℂ), 0<z.re → z.re<1 → χ.LFunction z=0 → 1/(B*Real.sqrt (T n)) ≤ |T n-abs z.im|) :
    ∃ K : ℝ, 0<K ∧ ∀ n (s:ℂ), |s.im|=T n → 1/16≤s.re → s.re≤2 →
      χ.LFunction s≠0 ∧ ‖logDeriv χ.LFunction s‖ ≤ K*T n := by
  classical
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let E (z : ℂ) := ∏ p ∈ q.primeFactors, twistedEulerFactor (ψ p) p z
  let A := ∑ p ∈ q.primeFactors, ‖Complex.log (p:ℂ)‖/(1-(p:ℝ)^(-(1/16:ℝ)))
  have eqχ (z : ℂ) (hz : z≠1) : χ.LFunction z=ψ.LFunction z*E z := by
    simpa only [ψ,E,twistedEulerFactor,changeLevel_primitiveCharacter] using
      (LFunction_changeLevel χ.conductor_dvd_level ψ (.inr hz))
  have hfar (n : ℕ) (z : ℂ) (h0 : 0<z.re) (h1 : z.re<1) (hz : ψ.LFunction z=0) :
      1/(B*Real.sqrt (T n)) ≤ |T n-abs z.im| := by
    apply far n z h0 h1
    rw [eqχ z (by rintro rfl; norm_num at h1),hz,zero_mul]
  obtain ⟨K,hK,bound⟩ := primitive_selected_horizontals ψ χ.primitiveCharacter_isPrimitive hB T hT hfar
  refine ⟨K+|A|,by positivity,fun n s him hlo hhi => ?_⟩
  have ht := hT n
  have hs1 : s≠1 := by rintro rfl; norm_num at him; linarith
  have hev : χ.LFunction =ᶠ[𝓝 s] ψ.LFunction*E :=
    (eventually_ne_nhds hs1).mono fun z hz => eqχ z hz
  obtain ⟨hn,hd,hb⟩ := finite_twisted_euler_logDeriv_bound q.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt)
    (fun p => ψ p) (fun p _ => ψ.norm_le_one _) (by norm_num : (0:ℝ)<1/16) hlo
  obtain ⟨hψ,hh⟩ := bound n s him hlo hhi
  refine ⟨by rw [eqχ s hs1]; exact mul_ne_zero hψ hn,?_⟩
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,logDeriv_mul s hψ hn (differentiableAt_LFunction ψ s (.inl hs1)) hd]
  apply (norm_add_le _ _).trans
  have hA : ‖logDeriv E s‖≤A := hb
  nlinarith only [hh,hA,le_abs_self A,mul_le_mul_of_nonneg_left (show 1≤T n by linarith) (abs_nonneg A)]

end Zeta23.Step4Compression.Analytic.Perron
