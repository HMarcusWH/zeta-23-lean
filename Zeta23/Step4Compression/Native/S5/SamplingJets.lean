import Zeta23.Step4Compression.Native.S5.GreenJets
import Zeta23.Step4Compression.Native.S5.SamplingDefinitions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Real Set Polynomial Filter
open scoped Topology
namespace Zeta23.Step4Compression.Native.S5

/-- Smooth positive-branch extension; never differentiate the causal seam
or the floor in the sampling sum. -/
def smoothSampling (A B : Polynomial ℚ) (z u : ℝ) : ℝ :=
  log u / sqrt u * smoothGreenBranch A B (log z-log u)

/-- Exact normalized jet for a single exponential mode. The first
polynomial multiplies log u and the second is the constant-log term.
The recursion is independent of z and never increases polynomial degree. -/
def samplingModePair (r : ℚ) (p : Polynomial ℚ) : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (p,0)
  | n+1 =>
    let w := samplingModePair r p n
    let c : ℚ := (n:ℚ)+1/2
    (-modeDerivative r w.1-Polynomial.C c*w.1,
      w.1-modeDerivative r w.2-Polynomial.C c*w.2)

private theorem modeDerivative_degree (r : ℚ) (p : Polynomial ℚ) :
    (modeDerivative r p).natDegree≤p.natDegree := by
  unfold modeDerivative
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _))
      (Polynomial.natDegree_C_mul_le _ _))

theorem sampling_mode_pair_degree (r : ℚ) (p : Polynomial ℚ) (n : ℕ) :
    (samplingModePair r p n).1.natDegree≤p.natDegree ∧
    (samplingModePair r p n).2.natDegree≤p.natDegree := by
  induction n with
  | zero => simp [samplingModePair]
  | succ n ih =>
    let w := samplingModePair r p n
    let c : ℚ := (n:ℚ)+1/2
    have ha := (modeDerivative_degree r w.1).trans ih.1
    have hb := (modeDerivative_degree r w.2).trans ih.2
    have hc := (Polynomial.natDegree_C_mul_le c w.1).trans ih.1
    have hd := (Polynomial.natDegree_C_mul_le c w.2).trans ih.2
    change (-modeDerivative r w.1-Polynomial.C c*w.1).natDegree≤p.natDegree ∧
      (w.1-modeDerivative r w.2-Polynomial.C c*w.2).natDegree≤p.natDegree
    exact ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using ha) hc),
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le ih.1 hb)) hd)⟩

def samplingJetA (A B : Polynomial ℚ) (n : ℕ) : ℝ→ℝ :=
  smoothGreenBranch (samplingModePair (1/2) A n).1
    (samplingModePair (-1/2) B n).1

def samplingJetB (A B : Polynomial ℚ) (n : ℕ) : ℝ→ℝ :=
  smoothGreenBranch (samplingModePair (1/2) A n).2
    (samplingModePair (-1/2) B n).2

theorem sampling_jetA_smooth (A B : Polynomial ℚ) (n : ℕ) :
    ContDiff ℝ ⊤ (samplingJetA A B n) := smoothGreenBranch_smooth _ _

theorem sampling_jetB_smooth (A B : Polynomial ℚ) (n : ℕ) :
    ContDiff ℝ ⊤ (samplingJetB A B n) := smoothGreenBranch_smooth _ _

@[simp] theorem sampling_jetA_zero (A B : Polynomial ℚ) :
    samplingJetA A B 0=smoothGreenBranch A B := rfl

@[simp] theorem sampling_jetB_zero (A B : Polynomial ℚ) :
    samplingJetB A B 0=0 := by
  funext w
  simp [samplingJetB,samplingModePair,smoothGreenBranch,ratEval]

theorem sampling_jetA_succ (A B : Polynomial ℚ) (n : ℕ) :
    samplingJetA A B (n+1)=
      -deriv (samplingJetA A B n) - (fun w=>((n:ℝ)+1/2)*samplingJetA A B n w) := by
  funext w
  simp only [samplingJetA,samplingModePair,smoothGreenBranch_deriv,
    smoothGreenBranch,ratEval_sub,ratEval_neg,ratEval_mul,ratEval_C,
    Pi.sub_apply,Pi.neg_apply]
  push_cast
  ring

theorem sampling_jetB_succ (A B : Polynomial ℚ) (n : ℕ) :
    samplingJetB A B (n+1)=
      samplingJetA A B n-deriv (samplingJetB A B n)-
        (fun w=>((n:ℝ)+1/2)*samplingJetB A B n w) := by
  funext w
  simp only [samplingJetA,samplingJetB,samplingModePair,smoothGreenBranch_deriv,
    smoothGreenBranch,ratEval_sub,ratEval_mul,ratEval_C,Pi.sub_apply]
  push_cast
  ring

/-- Exact differential chain in the positive multiplicative variable.
The logarithmic shift v is fixed throughout differentiation. -/
def samplingPullbackJet (A B : Polynomial ℚ) (n : ℕ) (v u : ℝ) : ℝ :=
  u^(-(n:ℝ)-1/2) *
    (log u*samplingJetA A B n (v-log u)+samplingJetB A B n (v-log u))

theorem sampling_pullback_jet_derivative (A B : Polynomial ℚ) (n : ℕ)
    (v u : ℝ) (hu : 0<u) :
    HasDerivAt (samplingPullbackJet A B n v)
      (samplingPullbackJet A B (n+1) v u) u := by
  let w := v-log u
  let a := samplingJetA A B n
  let b := samplingJetB A B n
  let r : ℝ := -(n:ℝ)-1/2
  have ha : HasDerivAt a (deriv a w) w :=
    ((sampling_jetA_smooth A B n).differentiable (by simp)).differentiableAt.hasDerivAt
  have hb : HasDerivAt b (deriv b w) w :=
    ((sampling_jetB_smooth A B n).differentiable (by simp)).differentiableAt.hasDerivAt
  have hl := Real.hasDerivAt_log hu.ne'
  have hw : HasDerivAt (fun x : ℝ => v - log x) (-u⁻¹) u := hl.const_sub v
  have hp := Real.hasDerivAt_rpow_const (p:=r) (Or.inl hu.ne')
  have h := hp.fun_mul ((hl.fun_mul (ha.comp u hw)).fun_add (hb.comp u hw))
  have hr : -(↑(n+1):ℝ)-1/2=r-1 := by dsimp [r]; push_cast; ring
  have hpow : u^r*u⁻¹=u^(r-1) := by rw [Real.rpow_sub_one hu.ne',div_eq_mul_inv]
  refine h.congr_deriv ?_
  symm
  unfold samplingPullbackJet
  rw [sampling_jetA_succ,sampling_jetB_succ,hr]
  simp only [Pi.sub_apply,Pi.neg_apply]
  change u^(r-1)*(log u*(-deriv a w-((n:ℝ)+1/2)*a w)+
    (a w-deriv b w-((n:ℝ)+1/2)*b w)) =
      r*u^(r-1)*(log u*a w+b w)+
      u^r*(u⁻¹*a w+log u*(deriv a w * -u⁻¹)+deriv b w * -u⁻¹)
  have hsplit : u^r*(u⁻¹*a w+log u*(deriv a w * -u⁻¹)+deriv b w * -u⁻¹)=
      (u^r*u⁻¹)*(a w-log u*deriv a w-deriv b w) := by ring
  rw [hsplit,hpow]
  dsimp [r]
  ring

theorem smooth_sampling_eq_zero_jet (A B : Polynomial ℚ) (z u : ℝ) (hu : 0<u) :
    smoothSampling A B z u=samplingPullbackJet A B 0 (log z) u := by
  simp only [smoothSampling,samplingPullbackJet,Nat.cast_zero,neg_zero,zero_sub,
    sampling_jetA_zero,sampling_jetB_zero,Pi.zero_apply,add_zero]
  rw [Real.sqrt_eq_rpow,Real.rpow_neg hu.le,div_eq_mul_inv]
  ring

theorem smooth_sampling_iterated_jet (A B : Polynomial ℚ) (z : ℝ) (n : ℕ) :
    ∀ u>0, iteratedDeriv n (smoothSampling A B z) u=
      samplingPullbackJet A B n (log z) u := by
  induction n with
  | zero =>
    intro u hu
    rw [iteratedDeriv_zero]
    exact smooth_sampling_eq_zero_jet A B z u hu
  | succ n ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (smoothSampling A B z) =ᶠ[𝓝 u]
        samplingPullbackJet A B n (log z) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      exact ih x hx
    rw [he.deriv_eq]
    exact (sampling_pullback_jet_derivative A B n (log z) u hu).deriv

theorem smooth_sampling_smooth_positive (A B : Polynomial ℚ) (z : ℝ) :
    ContDiffOn ℝ ⊤ (smoothSampling A B z) (Ioi 0) := by
  intro u hu
  have hu0 : 0<u := hu
  have hlog : ContDiffAt ℝ ⊤ log u := by fun_prop (disch := exact hu0.ne')
  have hsqrt : ContDiffAt ℝ ⊤ sqrt u := Real.contDiffAt_sqrt hu0.ne'
  have hw : ContDiffAt ℝ ⊤ (fun x : ℝ=>log z-log x) u :=
    contDiffAt_const.sub hlog
  have hbranch : ContDiffAt ℝ ⊤
      (fun x : ℝ=>smoothGreenBranch A B (log z-log x)) u :=
    (smoothGreenBranch_smooth A B).contDiffAt.comp u hw
  exact ((hlog.div hsqrt ((Real.sqrt_pos.2 hu0).ne')).mul hbranch).contDiffWithinAt

/-- Degree-bounded exact jet formula, including both modes and the
constant-log terms produced by differentiation. -/
theorem sampling_derivative_polynomial_representation (A B : Polynomial ℚ) (n : ℕ) :
    ∃ p q r s : Polynomial ℚ,
      p.natDegree≤A.natDegree ∧ q.natDegree≤A.natDegree ∧
      r.natDegree≤B.natDegree ∧ s.natDegree≤B.natDegree ∧
      ∀ (z u : ℝ),0<z→0<u→
        iteratedDeriv n (smoothSampling A B z) u=
          u^(-(n:ℝ)-1/2)*
          (log u*(exp ((log z - log u) / 2)*ratEval p (log z-log u)+
            exp (-(log z - log u) / 2)*ratEval r (log z-log u))+
            (exp ((log z - log u) / 2)*ratEval q (log z-log u)+
             exp (-(log z - log u) / 2)*ratEval s (log z-log u))) := by
  obtain ⟨hp,hq⟩ := sampling_mode_pair_degree (1/2) A n
  obtain ⟨hr,hs⟩ := sampling_mode_pair_degree (-1/2) B n
  refine ⟨(samplingModePair (1/2) A n).1,(samplingModePair (1/2) A n).2,
    (samplingModePair (-1/2) B n).1,(samplingModePair (-1/2) B n).2,
    hp,hq,hr,hs,?_⟩
  intro z u hz hu
  rw [smooth_sampling_iterated_jet A B z n u hu]
  rfl

private theorem sampling_jetA_iterated_succ (A B : Polynomial ℚ) (n k : ℕ) :
    iteratedDeriv k (samplingJetA A B (n+1)) 0=
      -iteratedDeriv (k+1) (samplingJetA A B n) 0-
        ((n:ℝ)+1/2)*iteratedDeriv k (samplingJetA A B n) 0 := by
  let a := samplingJetA A B n
  let c : ℝ := (n:ℝ)+1/2
  have ha : ContDiffAt ℝ k a 0 :=
    ((sampling_jetA_smooth A B n).of_le le_top).contDiffAt
  have hd : ContDiffAt ℝ k (deriv a) 0 := by
    change ContDiffAt ℝ k (deriv (smoothGreenBranch _ _)) 0
    rw [smoothGreenBranch_deriv]
    exact ((smoothGreenBranch_smooth _ _).of_le le_top).contDiffAt
  have hc : ContDiffAt ℝ k (fun w=>c*a w) 0 := contDiffAt_const.mul ha
  rw [sampling_jetA_succ]
  change iteratedDeriv k (fun w => -deriv a w - c * a w) 0 = _
  rw [iteratedDeriv_fun_sub hd.neg hc, iteratedDeriv_fun_neg, iteratedDeriv_const_mul c ha,
    ←iteratedDeriv_succ']

private theorem sampling_jetB_iterated_succ (A B : Polynomial ℚ) (n k : ℕ) :
    iteratedDeriv k (samplingJetB A B (n+1)) 0=
      iteratedDeriv k (samplingJetA A B n) 0-
      iteratedDeriv (k+1) (samplingJetB A B n) 0-
        ((n:ℝ)+1/2)*iteratedDeriv k (samplingJetB A B n) 0 := by
  let a := samplingJetA A B n
  let b := samplingJetB A B n
  let c : ℝ := (n:ℝ)+1/2
  have ha : ContDiffAt ℝ k a 0 :=
    ((sampling_jetA_smooth A B n).of_le le_top).contDiffAt
  have hb : ContDiffAt ℝ k b 0 :=
    ((sampling_jetB_smooth A B n).of_le le_top).contDiffAt
  have hd : ContDiffAt ℝ k (deriv b) 0 := by
    change ContDiffAt ℝ k (deriv (smoothGreenBranch _ _)) 0
    rw [smoothGreenBranch_deriv]
    exact ((smoothGreenBranch_smooth _ _).of_le le_top).contDiffAt
  have hc : ContDiffAt ℝ k (fun w=>c*b w) 0 := contDiffAt_const.mul hb
  rw [sampling_jetB_succ]
  change iteratedDeriv k (fun w => a w - deriv b w - c * b w) 0 = _
  rw [iteratedDeriv_fun_sub (ha.sub hd) hc, iteratedDeriv_fun_sub ha hd,
    iteratedDeriv_const_mul c hb,←iteratedDeriv_succ']

/-- A zero of order m in the smooth Green branch propagates through
the logarithmic pullback, with the exact leading coefficient (-1)^n.
This is the actual endpoint calculation, not a differentiation of floor. -/
theorem sampling_pullback_zero_jets (A B : Polynomial ℚ) (m : ℕ)
    (hz : ∀ k < m,iteratedDeriv k (smoothGreenBranch A B) 0=0)
    (hlead : iteratedDeriv m (smoothGreenBranch A B) 0=1) :
    ∀ n : ℕ,
      (∀ k : ℕ,k+n < m→iteratedDeriv k (samplingJetA A B n) 0=0) ∧
      (∀ k : ℕ,k+n=m→iteratedDeriv k (samplingJetA A B n) 0=(-1:ℝ)^n) ∧
      (∀ k : ℕ,k+n ≤ m→iteratedDeriv k (samplingJetB A B n) 0=0) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun k hk=>?_,fun k hk=>?_,fun k hk=>?_⟩
    · simpa only [sampling_jetA_zero] using hz k (by omega)
    · have he : k=m := by omega
      subst k
      simpa using hlead
    · simp
  | succ n ih =>
    obtain ⟨hA,hL,hB⟩ := ih
    refine ⟨fun k hk=>?_,fun k hk=>?_,fun k hk=>?_⟩
    · rw [sampling_jetA_iterated_succ,hA (k+1) (by omega),hA k (by omega)]
      ring
    · rw [sampling_jetA_iterated_succ,hL (k+1) (by omega),hA k (by omega),pow_succ]
      ring
    · rw [sampling_jetB_iterated_succ,hA k (by omega),hB (k+1) (by omega),hB k (by omega)]
      ring

/-- S5.05c: the exact smooth endpoint jet at each real z>=1.
The same rational polynomials represent the causal kernel on its
positive half-line. The leading derivative is -log z*z^(1/2-2j). -/
theorem green_sampling_endpoint_bound (j : ℕ) (hj : 1≤j) :
    ∃ A B : Polynomial ℚ,A.natDegree≤j-1 ∧ B.natDegree≤j-1 ∧
      (∀ s≥0,green j s=smoothGreenBranch A B s) ∧
      ∀ z≥1,ContDiffOn ℝ ⊤ (smoothSampling A B z) (Ioi 0) ∧
        (∀ k : ℕ,k≤2*j-2→iteratedDeriv k (smoothSampling A B z) z=0) ∧
        iteratedDeriv (2*j-1) (smoothSampling A B z) z =
          -log z*z^(1/2-2*(j:ℝ)) ∧
        |iteratedDeriv (2*j-1) (smoothSampling A B z) z|≤
          (1+log z)*z^(1/2-2*(j:ℝ)) := by
  obtain ⟨A,B,hA,hB,hgreen,hzero,hlead⟩ := green_positive_branch_jets j hj
  let m := 2*j-1
  have hjets := sampling_pullback_zero_jets A B m
    (fun k hk=>hzero k (by dsimp [m] at hk; omega)) hlead
  refine ⟨A,B,hA,hB,hgreen,fun z hz=>⟨smooth_sampling_smooth_positive A B z,?_,?_,?_⟩⟩
  · intro k hk
    have hz0 : 0<z := by linarith
    have hk' : k < m := by dsimp [m]; omega
    obtain ⟨ha,_,hb⟩ := hjets k
    rw [smooth_sampling_iterated_jet A B z k z hz0]
    unfold samplingPullbackJet
    rw [sub_self]
    have ha' : samplingJetA A B k 0=0 := by
      simpa only [iteratedDeriv_zero] using ha 0 (by omega)
    have hb' : samplingJetB A B k 0=0 := by
      simpa only [iteratedDeriv_zero] using hb 0 (by omega)
    rw [ha',hb']
    ring
  · have hz0 : 0<z := by linarith
    obtain ⟨_,ha,hb⟩ := hjets m
    have ha' : samplingJetA A B m 0=(-1:ℝ)^m := by
      simpa only [iteratedDeriv_zero] using ha 0 (by omega)
    have hb' : samplingJetB A B m 0=0 := by
      simpa only [iteratedDeriv_zero] using hb 0 (by omega)
    have hodd : m=2*(j-1)+1 := by dsimp [m]; omega
    have hm : (m:ℝ)=2*(j:ℝ)-1 := by
      rw [hodd]; push_cast [Nat.cast_sub hj]; ring
    have hsign : (-1:ℝ)^m= -1 := by rw [hodd,pow_succ,pow_mul]; norm_num
    change iteratedDeriv m (smoothSampling A B z) z=_
    rw [smooth_sampling_iterated_jet A B z m z hz0]
    unfold samplingPullbackJet
    rw [sub_self,ha',hb',hsign,hm]
    rw [show -(2*(j:ℝ)-1)-1/2=1/2-2*(j:ℝ) by ring]
    ring
  · have hz0 : 0<z := by linarith
    obtain ⟨_,ha,hb⟩ := hjets m
    have ha' : samplingJetA A B m 0=(-1:ℝ)^m := by
      simpa only [iteratedDeriv_zero] using ha 0 (by omega)
    have hb' : samplingJetB A B m 0=0 := by
      simpa only [iteratedDeriv_zero] using hb 0 (by omega)
    have hodd : m=2*(j-1)+1 := by dsimp [m]; omega
    have hm : (m:ℝ)=2*(j:ℝ)-1 := by
      rw [hodd]; push_cast [Nat.cast_sub hj]; ring
    change |iteratedDeriv m (smoothSampling A B z) z|≤_
    rw [smooth_sampling_iterated_jet A B z m z hz0]
    unfold samplingPullbackJet
    rw [sub_self,ha',hb',hm,add_zero,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
      abs_of_nonneg (Real.rpow_nonneg hz0.le _),abs_of_nonneg (Real.log_nonneg hz)]
    rw [show -(2*(j:ℝ)-1)-1/2=1/2-2*(j:ℝ) by ring]
    nlinarith only [Real.rpow_nonneg hz0.le (1/2-2*(j:ℝ))]

end Zeta23.Step4Compression.Native.S5
