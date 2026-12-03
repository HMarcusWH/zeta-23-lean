import Zeta23.Step4Compression.Native.S5.GreenPolynomial

noncomputable section
open Real Polynomial Set
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5

/-- Smooth positive branch, defined separately from the causal kernel. -/
def smoothGreenBranch (A B : Polynomial ℚ) (s : ℝ) : ℝ :=
  exp (s/2)*ratEval A s+exp (-s/2)*ratEval B s

def modeDerivative (r : ℚ) (p : Polynomial ℚ) : Polynomial ℚ :=
  p.derivative+Polynomial.C r*p

theorem smoothGreenBranch_smooth (A B : Polynomial ℚ) :
    ContDiff ℝ ⊤ (smoothGreenBranch A B) := by
  have hA : ContDiff ℝ ⊤ (ratEval A) := by
    change ContDiff ℝ ⊤ (fun s : ℝ => (A.map (algebraMap ℚ ℝ)).eval s)
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      (A.contDiff_aeval (𝕜 := ℝ) ⊤)
  have hB : ContDiff ℝ ⊤ (ratEval B) := by
    change ContDiff ℝ ⊤ (fun s : ℝ => (B.map (algebraMap ℚ ℝ)).eval s)
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      (B.contDiff_aeval (𝕜 := ℝ) ⊤)
  exact ((contDiff_id.div_const 2).exp.mul hA).add
    ((contDiff_id.neg.div_const 2).exp.mul hB)

theorem exp_rat_mode_hasDerivAt (r : ℚ) (p : Polynomial ℚ) (s : ℝ) :
    HasDerivAt (fun x : ℝ=>exp ((r:ℝ)*x)*ratEval p x)
      (exp ((r:ℝ)*s)*ratEval (modeDerivative r p) s) s := by
  have hExp : HasDerivAt (fun x : ℝ => exp ((r:ℝ)*x))
      (exp ((r:ℝ)*s) * (r:ℝ)) s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (r:ℝ)).exp
  have hh := hExp.fun_mul (ratEval_hasDerivAt p s)
  refine hh.congr_deriv ?_
  simp only [modeDerivative, ratEval_add, ratEval_mul, ratEval_C]
  ring

theorem smoothGreenBranch_deriv (A B : Polynomial ℚ) :
    deriv (smoothGreenBranch A B)=
      smoothGreenBranch (modeDerivative (1/2) A) (modeDerivative (-1/2) B) := by
  funext s
  have hA := exp_rat_mode_hasDerivAt (1/2) A s
  have hB := exp_rat_mode_hasDerivAt (-1/2) B s
  have he : smoothGreenBranch A B =
      (fun x : ℝ=>exp (((1/2:ℚ):ℝ)*x)*ratEval A x+
        exp (((-1/2:ℚ):ℝ)*x)*ratEval B x) := by
    funext x
    unfold smoothGreenBranch
    push_cast
    congr 2 <;> ring
  rw [he,(hA.fun_add hB).deriv]
  unfold smoothGreenBranch
  push_cast
  congr 2 <;> ring

theorem modeDerivative_twice (r : ℚ) (p : Polynomial ℚ) :
    modeDerivative r (modeDerivative r p)=
      p.derivative.derivative+Polynomial.C (2*r)*p.derivative+Polynomial.C (r*r)*p := by
  unfold modeDerivative
  rw [Polynomial.derivative_add,Polynomial.derivative_C_mul,show (2*r:ℚ)=r+r by ring,
    Polynomial.C_add,Polynomial.C_mul]
  ring

theorem next_mode_ode (A B P Q : Polynomial ℚ)
    (hP : P.derivative+Polynomial.C (1:ℚ)*P=A)
    (hQ : Q.derivative+Polynomial.C (-1:ℚ)*Q=B) :
    (fun s=>deriv (deriv (smoothGreenBranch (greenNextA A P Q) (greenNextB B P Q))) s)=
      (fun s=>smoothGreenBranch A B s+(1/4:ℝ)*
        smoothGreenBranch (greenNextA A P Q) (greenNextB B P Q) s) := by
  let A' := greenNextA A P Q
  let B' := greenNextB B P Q
  have hp : P.derivative+P=A := by simpa using hP
  have hq : Q.derivative-Q=B := by simpa [sub_eq_add_neg] using hQ
  have hp' : P.derivative.derivative+P.derivative=A.derivative := by
    simpa only [Polynomial.derivative_add] using congrArg Polynomial.derivative hp
  have hq' : Q.derivative.derivative-Q.derivative=B.derivative := by
    simpa only [Polynomial.derivative_sub] using congrArg Polynomial.derivative hq
  have hA : A'.derivative.derivative+A'.derivative=A := by
    dsimp [A',greenNextA]
    simp only [Polynomial.derivative_sub,Polynomial.derivative_C,sub_zero,rationalPrimitive_derivative]
    rw [← hp']
    ring
  have hB : B'.derivative.derivative-B'.derivative=B := by
    dsimp [B',greenNextB]
    simp only [Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_C,
      add_zero,rationalPrimitive_derivative]
    rw [← hq']
    ring
  have hA' : modeDerivative (1/2) (modeDerivative (1/2) A')=
      A+Polynomial.C (1/4:ℚ)*A' := by
    rw [modeDerivative_twice]
    norm_num
    rw [hA]
  have hB' : modeDerivative (-1/2) (modeDerivative (-1/2) B')=
      B+Polynomial.C (1/4:ℚ)*B' := by
    rw [modeDerivative_twice]
    have h : (2*(-1/2):ℚ)= -1 := by norm_num
    rw [h,Polynomial.C_neg,Polynomial.C_1,neg_mul,one_mul,← sub_eq_add_neg,hB]
    norm_num
  change (fun s=>deriv (deriv (smoothGreenBranch A' B')) s)=_
  rw [smoothGreenBranch_deriv,smoothGreenBranch_deriv,hA',hB']
  funext s
  simp only [smoothGreenBranch,ratEval_add,ratEval_mul,ratEval_C]
  norm_num
  ring

theorem next_mode_zero_jets (A B P Q : Polynomial ℚ)
    (hP : P.derivative+Polynomial.C (1:ℚ)*P=A)
    (hQ : Q.derivative+Polynomial.C (-1:ℚ)*Q=B) :
    smoothGreenBranch (greenNextA A P Q) (greenNextB B P Q) 0=0 ∧
      deriv (smoothGreenBranch (greenNextA A P Q) (greenNextB B P Q)) 0=0 := by
  constructor
  · simp [smoothGreenBranch,greenNextA,greenNextB]
  · rw [smoothGreenBranch_deriv]
    have hp := congrArg (fun p : Polynomial ℚ=>ratEval p 0) hP
    have hq := congrArg (fun p : Polynomial ℚ=>ratEval p 0) hQ
    simp only [ratEval_add,ratEval_mul,ratEval_C] at hp hq
    simp only [smoothGreenBranch,modeDerivative,greenNextA,greenNextB,zero_div,neg_zero,
      Real.exp_zero,one_mul,Polynomial.derivative_add,Polynomial.derivative_sub,
      Polynomial.derivative_C,rationalPrimitive_derivative,sub_zero,add_zero,ratEval_add,
      ratEval_sub,ratEval_mul,ratEval_C]
    simp only [ratEval_zero_point] at hp hq ⊢
    norm_num at hp hq ⊢
    linarith only [hp,hq]

/-- Iterated derivatives of the smooth extension obey the causal
second-order Green recurrence. No global derivative at the seam is used. -/
theorem next_mode_jet_recurrence (A B P Q : Polynomial ℚ)
    (hP : P.derivative+Polynomial.C (1:ℚ)*P=A)
    (hQ : Q.derivative+Polynomial.C (-1:ℚ)*Q=B) (k : ℕ) :
    iteratedDeriv (k+2) (smoothGreenBranch (greenNextA A P Q) (greenNextB B P Q)) 0=
      iteratedDeriv k (smoothGreenBranch A B) 0+
      (1/4:ℝ)*iteratedDeriv k (smoothGreenBranch (greenNextA A P Q) (greenNextB B P Q)) 0 := by
  let f := smoothGreenBranch (greenNextA A P Q) (greenNextB B P Q)
  let g := smoothGreenBranch A B
  have hf := smoothGreenBranch_smooth (greenNextA A P Q) (greenNextB B P Q)
  have hg := smoothGreenBranch_smooth A B
  have hode : deriv (deriv f)=g+(fun s=>(1/4:ℝ)*f s) :=
    next_mode_ode A B P Q hP hQ
  have hf' : ContDiffAt ℝ k f 0 := (hf.of_le le_top).contDiffAt
  have hg' : ContDiffAt ℝ k g 0 := (hg.of_le le_top).contDiffAt
  have hf'' : ContDiffAt ℝ k (fun s=>(1/4:ℝ)*f s) 0 := contDiffAt_const.mul hf'
  change iteratedDeriv (k+2) f 0=iteratedDeriv k g 0+(1/4:ℝ)*iteratedDeriv k f 0
  rw [iteratedDeriv_succ',iteratedDeriv_succ',hode,
    iteratedDeriv_add hg' hf'',iteratedDeriv_const_mul _ hf']

theorem green_positive_branch_jets (j : ℕ) (hj : 1≤j) :
    ∃ A B : Polynomial ℚ,A.natDegree≤j-1 ∧ B.natDegree≤j-1 ∧
      (∀ s≥0,green j s=smoothGreenBranch A B s) ∧
      (∀ k : ℕ,k≤2*j-2 → iteratedDeriv k (smoothGreenBranch A B) 0=0) ∧
      iteratedDeriv (2*j-1) (smoothGreenBranch A B) 0=1 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,j=n+1 := ⟨j-1,by omega⟩
  clear hj
  induction n with
  | zero =>
    refine ⟨Polynomial.C 1,Polynomial.C (-1),by simp,by simp,?_,?_,?_⟩
    · intro s hs
      simp [green,causalGreenOne,hs,smoothGreenBranch,ratEval,sub_eq_add_neg]
    · intro k hk
      have hk0 : k=0 := by omega
      subst k
      simp [smoothGreenBranch]
    · rw [show 2*(0+1)-1=1 by omega,iteratedDeriv_one,smoothGreenBranch_deriv]
      norm_num [smoothGreenBranch,modeDerivative]
  | succ n ih =>
    obtain ⟨A,B,hA,hB,hgreen,hzero,hlead⟩ := ih
    obtain ⟨P,hP,hPe⟩ := exists_rational_exp_primitive (1:ℚ) one_ne_zero n A (by simpa using hA)
    obtain ⟨Q,hQ,hQe⟩ := exists_rational_exp_primitive (-1:ℚ) (by norm_num) n B (by simpa using hB)
    let A' := greenNextA A P Q
    let B' := greenNextB B P Q
    let f := smoothGreenBranch A' B'
    obtain ⟨hA',hB'⟩ := green_next_degrees n A B P Q (by simpa using hA) (by simpa using hB) hP hQ
    have hrepr : ∀ s≥0,green (n+2) s=f s :=
      green_rational_step n A B P Q hgreen hPe hQe
    have hrec (k : ℕ) : iteratedDeriv (k+2) f 0=
        iteratedDeriv k (smoothGreenBranch A B) 0+(1/4:ℝ)*iteratedDeriv k f 0 :=
      next_mode_jet_recurrence A B P Q hPe hQe k
    obtain ⟨hf0,hf1⟩ := next_mode_zero_jets A B P Q hPe hQe
    have hz : ∀ k≤2*n+2,iteratedDeriv k f 0=0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        rcases k with _|k
        · simpa only [iteratedDeriv_zero] using hf0
        rcases k with _|k
        · simpa only [Nat.zero_add, iteratedDeriv_one, f] using hf1
        · have hk' : k≤2*(n+1)-2 := by omega
          change iteratedDeriv (k+2) f 0=0
          rw [hrec,hzero k hk',ih k (by omega) (by omega)]
          ring
    have hlead' : iteratedDeriv (2*n+3) f 0=1 := by
      have h := hrec (2*n+1)
      have hp : iteratedDeriv (2*n+1) (smoothGreenBranch A B) 0=1 := by
        convert hlead using 2 <;> omega
      rw [hp,hz (2*n+1) (by omega)] at h
      simpa using h
    refine ⟨A',B',by simpa [A'] using hA',by simpa [B'] using hB',hrepr,?_,?_⟩
    · intro k hk
      exact hz k (by omega)
    · convert hlead' using 2 <;> omega

/-- Exact independent expected statement for the right jets. -/
theorem green_right_endpoint_jets (j : ℕ) (hj : 1≤j) :
    ∃ A B : Polynomial ℚ,A.natDegree≤j-1 ∧ B.natDegree≤j-1 ∧
      let f : ℝ→ℝ := fun s=>exp (s/2)*(A.map (algebraMap ℚ ℝ)).eval s+
        exp (-s/2)*(B.map (algebraMap ℚ ℝ)).eval s
      (∀ s≥0,green j s=f s) ∧
      (∀ k : ℕ,k≤2*j-2 → iteratedDeriv k f 0=0) ∧
      iteratedDeriv (2*j-1) f 0=1 := by
  exact green_positive_branch_jets j hj

end Zeta23.Step4Compression.Native.S5
