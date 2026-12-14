import Zeta23.ThmE.FullLineChiProof
import Zeta23.Step4Compression.Analytic.Perron.CharacterRampLine

/-! Reflection of the raw logarithmic derivative to the line Re(s)=1/16.
The inverse character, both gamma factors and the imprimitive Euler factors
are included. The proof also covers the primitive character of conductor one. -/
noncomputable section
open Real Complex Set Filter MeasureTheory DirichletCharacter Finset
open scoped Topology
open Zeta23.ThmE
namespace Zeta23.Step4Compression.Analytic.Perron

/-- The gamma factor with the symmetric conductor power. -/
def characterArchFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q:ℂ)^(s/2)*gammaFactor χ s

private theorem characterArchFactor_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ k : ℕ, k≤1 ∧ characterArchFactor χ = archChi q k := by
  obtain ⟨k,hk,h⟩ := exists_parity' χ
  exact ⟨k,hk,funext fun s => by rw [characterArchFactor,archChi,h]⟩

private theorem characterArchFactor_regular {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0<s.re) : characterArchFactor χ s ≠ 0 ∧ DifferentiableAt ℂ (characterArchFactor χ) s := by
  obtain ⟨k,_,hk⟩ := characterArchFactor_eq χ
  rw [hk]
  exact ⟨archChi_ne_zero q k hs,
    (archChi_differentiableOn q k s hs).differentiableAt (Zeta23.RvM.isOpen_rightHalfPlane.mem_nhds hs)⟩

/-- On the inner strip, shifting the digamma argument by 1 places it in
the archived Stirling range. The recurrence costs at most 1 at |Im s|≥6. -/
theorem arch_logDeriv_inner_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ K : ℝ, 0<K ∧ ∀ s : ℂ, 0<s.re → s.re≤1 → 6≤|s.im| →
      ‖logDeriv (characterArchFactor χ) s‖ ≤ K*Real.log (|s.im|+3) := by
  obtain ⟨k,hk,he⟩ := characterArchFactor_eq χ
  obtain ⟨C,hC,hψ⟩ := digamma_growth_wide
  let B := ‖(Real.log q:ℂ)/2‖ + ‖-(Real.log Real.pi:ℂ)/2‖
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B+C+1,by positivity,fun s hs hs1 ht => ?_⟩
  let w : ℂ := (s+(k:ℂ))/2
  have hkR : (k:ℝ)≤1 := by exact_mod_cast hk
  have hk0 : (0:ℝ)≤k := by positivity
  have hw0 : 0<w.re := by simp [w]; linarith
  have hw1 : w.re≤1 := by simp [w]; linarith
  have him : |w.im|=|s.im|/2 := by simp [w,abs_div]
  have hwbig : 1≤‖w‖ := by have h := Complex.abs_im_le_norm w; rw [him] at h; linarith
  have hrec := Complex.digamma_apply_add_one w (fun n e => by
    have := congrArg Complex.re e; simp at this; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hg := hψ (w+1) (by simp; linarith) (by simp; linarith)
  have hh : Real.log (2+|(w+1).im|) ≤ Real.log (|s.im|+3) := by
    simp only [add_im,one_im,add_zero,him]
    exact Real.log_le_log (by positivity) (by linarith)
  have hinv : ‖w⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hwbig
  have hL := one_le_log_abs_add_three ht
  have hd : ‖Complex.digamma w‖ ≤ C*Real.log (|s.im|+3)+1 := by
    have h := norm_sub_le (Complex.digamma (w+1)) w⁻¹
    have eqw : Complex.digamma w = Complex.digamma (w+1)-w⁻¹ := by rw [hrec,add_sub_cancel_right]
    rw [← eqw] at h
    linarith only [h,hg.trans (mul_le_mul_of_nonneg_left hh hC.le),hinv]
  rw [he,logDeriv_archChi q k hs]
  apply ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans
  change _+(_+‖(1/2:ℂ)*Complex.digamma w‖) ≤ _
  rw [norm_mul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have hB' := mul_le_mul_of_nonneg_left hL hB
  have hh' : 0≤C*Real.log (|s.im|+3) := mul_nonneg hC.le (by linarith)
  dsimp only [B] at *
  nlinarith only [hB',hL,hd,hh']

private theorem completed_eq_characterArchFactor_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0<s.re) : completedLSym χ s = characterArchFactor χ s * χ.LFunction s := by
  have hn : s≠0 := by rintro rfl; norm_num at hs
  have hγ : gammaFactor χ s ≠ 0 := (mul_ne_zero_iff.mp (characterArchFactor_regular χ hs).1).2
  have h := (eq_div_iff hγ).mp (LFunction_eq_completed_div_gammaFactor χ s (.inl hn))
  unfold completedLSym characterArchFactor
  rw [← h]
  ring

private theorem completed_logDeriv_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (hL : χ.LFunction s≠0) :
    logDeriv (completedLSym χ) s = logDeriv (characterArchFactor χ) s + logDeriv χ.LFunction s := by
  have e : completedLSym χ =ᶠ[𝓝 s] characterArchFactor χ*χ.LFunction :=
    by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
      exact completed_eq_characterArchFactor_mul χ hz
  obtain ⟨hA,hd⟩ := characterArchFactor_regular χ hs
  rw [(logDeriv_congr_nhds e).eq_of_nhds,logDeriv_mul s hA hL hd (differentiableAt_LFunction χ s (.inl hs1))]

private theorem root_ne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    rootNumber χ ≠ 0 := by
  rcases eq_or_ne q 1 with rfl|hq
  · rw [rootNumber_modOne]; norm_num
  · exact rootNumber_ne_zero (show 1<q by have := NeZero.pos q; omega) hp

/-- The derivative functional equation at regular interior points. It
requires only local differentiability, including for the conductor-one pole. -/
theorem primitive_raw_reflection {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {s : ℂ} (hs : 0<s.re) (hs1 : s.re<1) (hL : (χ⁻¹).LFunction (1-s)≠0) :
    χ.LFunction s≠0 ∧ logDeriv χ.LFunction s =
      -(logDeriv (characterArchFactor χ⁻¹) (1-s)+logDeriv (χ⁻¹).LFunction (1-s))-logDeriv (characterArchFactor χ) s := by
  let w : ℂ := 1-s
  have hwr : 0<w.re := by simp [w]; linarith
  have hsne : s≠1 := by rintro rfl; norm_num at hs1
  have hwne : w≠1 := by intro h; have hh := congrArg Complex.re h; simp [w] at hh; linarith
  have hws : 1-w=s := by dsimp [w]; ring
  have hfe := completedLSym_one_sub hp w
  rw [hws,completed_eq_characterArchFactor_mul χ hs,completed_eq_characterArchFactor_mul χ⁻¹ hwr] at hfe
  have hn : χ.LFunction s≠0 := by
    intro hh; rw [hh,mul_zero] at hfe
    exact (mul_ne_zero (root_ne χ hp) (mul_ne_zero (characterArchFactor_regular χ⁻¹ hwr).1 hL)) hfe.symm
  have hev : completedLSym χ =ᶠ[𝓝 s] characterArchFactor χ*χ.LFunction :=
    by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
      exact completed_eq_characterArchFactor_mul χ hz
  have hd : DifferentiableAt ℂ (completedLSym χ) (1-w) := by
    rw [hws]
    exact ((characterArchFactor_regular χ hs).2.mul (differentiableAt_LFunction χ s (.inl hsne))).congr_of_eventuallyEq hev
  have ee : completedLSym χ ∘ (fun u : ℂ => 1-u) = fun v => rootNumber χ*completedLSym χ⁻¹ v :=
    funext (completedLSym_one_sub hp)
  have hh := logDeriv_comp (x:=w) hd (show DifferentiableAt ℂ (fun u : ℂ => 1-u) w by fun_prop)
  rw [ee,logDeriv_const_mul _ _ (root_ne χ hp),hws,completed_logDeriv_split χ hs hsne hn,
    completed_logDeriv_split χ⁻¹ hwr hwne hL] at hh
  have hder : deriv (fun u : ℂ => 1-u) w = -1 := by rw [deriv_const_sub,deriv_id'']
  rw [hder] at hh
  exact ⟨hn,by change _= -(logDeriv (characterArchFactor χ⁻¹) w+_)-_; linear_combination hh⟩

/-- The gap to the reflected line 15/16 is positive. Both sides of the
functional equation therefore give a uniform bound along Re s=1/16. -/
theorem primitive_sixteenth_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (free : ∀ z : ℂ, 7/8<z.re → z≠1 → (χ⁻¹).LFunction z≠0) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, s.re=1/16 → χ.LFunction s≠0 ∧
      (6≤|s.im| → ‖logDeriv χ.LFunction s‖ ≤ C*Real.log (|s.im|+3)) := by
  obtain ⟨A,hA,harch⟩ := arch_logDeriv_inner_strip χ
  obtain ⟨B,hB,harch'⟩ := arch_logDeriv_inner_strip χ⁻¹
  obtain ⟨C,hC,hraw⟩ := character_logDeriv_gap_strip χ⁻¹ free
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hlq := Real.log_nonneg hq
  refine ⟨A+B+C*(Real.log q+1),by positivity,fun s hs => ?_⟩
  let z := 1-s
  have hr : z.re=15/16 := by simp [z,hs]; norm_num
  have hi : |z.im|=|s.im| := by simp [z]
  have hz : z≠1 := by intro h; rw [h] at hr; norm_num at hr
  have hn := free z (by rw [hr]; norm_num) hz
  obtain ⟨h,e⟩ := primitive_raw_reflection χ hp (s:=s) (by linarith) (by linarith) hn
  refine ⟨h,fun ht => ?_⟩
  have ht' : 6≤|z.im| := by rwa [hi]
  have h1 := harch s (by linarith) (by linarith) ht
  have h2 := harch' z (by linarith) (by linarith) ht'
  have h3 := hraw z ht' (by linarith) (by linarith)
  rw [hi] at h2 h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (fixed_log_le hq ht) hC.le)
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  change ‖logDeriv (characterArchFactor χ⁻¹) z + logDeriv (χ⁻¹).LFunction z‖ + _ ≤ _
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  linarith only [h1,h2,h4]

/-- Passing from the primitive conductor to any multiple costs a bounded
sum of Euler-factor logarithmic derivatives on the entire 1/16 line. -/
theorem character_sixteenth_line
    (free : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ), 7/8<z.re → z≠1 → χ.LFunction z≠0)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, s.re=1/16 → χ.LFunction s≠0 ∧
      (6≤|s.im| → ‖logDeriv χ.LFunction s‖ ≤ C*Real.log (|s.im|+3)) := by
  classical
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let E (z : ℂ) := ∏ p ∈ q.primeFactors, twistedEulerFactor (ψ p) p z
  let K := ∑ p ∈ q.primeFactors, ‖Complex.log (p:ℂ)‖/(1-(p:ℝ)^(-(1/16:ℝ)))
  obtain ⟨C,hC,bound⟩ := primitive_sixteenth_line ψ χ.primitiveCharacter_isPrimitive (free _)
  refine ⟨C+|K|,by positivity,fun s hs => ?_⟩
  have hs1 : s≠1 := by intro he; rw [he] at hs; norm_num at hs
  have he (z : ℂ) (hz : z≠1) : χ.LFunction z = ψ.LFunction z*E z := by
    simpa only [ψ,E,twistedEulerFactor,changeLevel_primitiveCharacter] using
      (LFunction_changeLevel χ.conductor_dvd_level ψ (.inr hz))
  have hev : χ.LFunction =ᶠ[𝓝 s] ψ.LFunction*E :=
    (eventually_ne_nhds hs1).mono fun z hz => he z hz
  obtain ⟨hn,hd,hb⟩ := finite_twisted_euler_logDeriv_bound q.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt)
    (fun p => ψ p) (fun p _ => ψ.norm_le_one _) (by norm_num : (0:ℝ)<1/16) hs.ge
  obtain ⟨hψ,hh⟩ := bound s hs
  refine ⟨by rw [he s hs1]; exact mul_ne_zero hψ hn,fun ht => ?_⟩
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,logDeriv_mul s hψ hn (differentiableAt_LFunction ψ s (.inl hs1)) hd]
  apply (norm_add_le _ _).trans
  have hK : ‖logDeriv E s‖ ≤ K := hb
  have hL := mul_le_mul_of_nonneg_left (one_le_log_abs_add_three ht) (abs_nonneg K)
  nlinarith only [hh ht,hK,le_abs_self K,hL]

end Zeta23.Step4Compression.Analytic.Perron
