import Zeta23.Step4Compression.Native.S5Prefix.GreenPowers

noncomputable section
open Real Polynomial Set MeasureTheory
open scoped BigOperators
open Zeta23.Step4Compression.Native.S5Prefix
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5

/-- Rational primitive with zero constant coefficient. -/
def rationalPrimitive (p : Polynomial ℚ) : Polynomial ℚ :=
  p.sum fun n a=>Polynomial.monomial (n+1) (a/(n+1:ℚ))

theorem rationalPrimitive_derivative (p : Polynomial ℚ) :
    (rationalPrimitive p).derivative=p := by
  classical
  unfold rationalPrimitive
  rw [Polynomial.sum_def,Polynomial.derivative_sum]
  calc
    _ = ∑ n ∈ p.support,Polynomial.monomial n (p.coeff n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Polynomial.derivative_monomial_succ]
      congr 1
      field_simp
    _ = p := Polynomial.sum_monomial_eq p

theorem rationalPrimitive_degree (p : Polynomial ℚ) :
    (rationalPrimitive p).natDegree≤p.natDegree+1 := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [rationalPrimitive,Polynomial.sum_def,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  have hn' := Polynomial.le_natDegree_of_mem_supp n hn
  rw [Polynomial.coeff_monomial,if_neg (by omega : n+1≠m)]

/-- On a bounded-degree polynomial space, D+c is invertible when c is
nonzero. The recursion is rational, and does not increase degree. -/
theorem exists_rational_exp_primitive (c : ℚ) (hc : c≠0) (n : ℕ) :
    ∀ p : Polynomial ℚ,p.natDegree≤n →
      ∃ q : Polynomial ℚ,q.natDegree≤n ∧ q.derivative+Polynomial.C c*q=p := by
  induction n with
  | zero =>
    intro p hp
    have hp' : p.natDegree=0 := by omega
    refine ⟨Polynomial.C c⁻¹*p,(Polynomial.natDegree_C_mul_le _ _).trans hp,?_⟩
    rw [Polynomial.derivative_C_mul,Polynomial.derivative_of_natDegree_zero hp',mul_zero,zero_add]
    rw [← mul_assoc,← Polynomial.C_mul,mul_inv_cancel₀ hc,Polynomial.C_1,one_mul]
  | succ n ih =>
    intro p hp
    have hd : p.derivative.natDegree≤n := by
      have hh := Polynomial.natDegree_derivative_le p
      omega
    obtain ⟨q,hq,he⟩ := ih p.derivative hd
    refine ⟨Polynomial.C c⁻¹*(p-q),?_ ,?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le hp (hq.trans (Nat.le_succ n))))
    · rw [Polynomial.derivative_C_mul,Polynomial.derivative_sub,← mul_assoc,
        ← Polynomial.C_mul,mul_inv_cancel₀ hc,Polynomial.C_1,one_mul]
      have h : p.derivative-q.derivative=Polynomial.C c*q := by
        rw [← he]
        ring
      rw [h,← mul_assoc,← Polynomial.C_mul,inv_mul_cancel₀ hc,Polynomial.C_1,one_mul]
      ring

def ratEval (p : Polynomial ℚ) (s : ℝ) : ℝ :=
  (p.map (algebraMap ℚ ℝ)).eval s

@[simp] theorem ratEval_add (p q : Polynomial ℚ) (s : ℝ) :
    ratEval (p+q) s=ratEval p s+ratEval q s := by simp [ratEval]
@[simp] theorem ratEval_sub (p q : Polynomial ℚ) (s : ℝ) :
    ratEval (p-q) s=ratEval p s-ratEval q s := by simp [ratEval]
@[simp] theorem ratEval_neg (p : Polynomial ℚ) (s : ℝ) :
    ratEval (-p) s= -ratEval p s := by simp [ratEval]
@[simp] theorem ratEval_C (a : ℚ) (s : ℝ) :
    ratEval (Polynomial.C a) s=(a:ℝ) := by simp [ratEval]
@[simp] theorem ratEval_mul (p q : Polynomial ℚ) (s : ℝ) :
    ratEval (p*q) s=ratEval p s*ratEval q s := by simp [ratEval]
@[simp] theorem ratEval_zero_point (p : Polynomial ℚ) :
    ratEval p 0=((p.eval 0 : ℚ) : ℝ) :=
  Polynomial.eval_zero_map (algebraMap ℚ ℝ) p

theorem ratEval_hasDerivAt (p : Polynomial ℚ) (s : ℝ) :
    HasDerivAt (ratEval p) (ratEval p.derivative s) s := by
  change HasDerivAt (fun u : ℝ => (p.map (algebraMap ℚ ℝ)).eval u)
    ((p.derivative.map (algebraMap ℚ ℝ)).eval s) s
  rw [← Polynomial.derivative_map]
  exact (p.map (algebraMap ℚ ℝ)).hasDerivAt s

theorem ratEval_continuous (p : Polynomial ℚ) : Continuous (ratEval p) := by
  exact continuous_iff_continuousAt.mpr (fun s=>(ratEval_hasDerivAt p s).continuousAt)

theorem rational_poly_integral (p : Polynomial ℚ) (s : ℝ) :
    (∫ u in (0:ℝ)..s,ratEval p u)=
      ratEval (rationalPrimitive p) s-ratEval (rationalPrimitive p) 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    simpa only [rationalPrimitive_derivative] using ratEval_hasDerivAt (rationalPrimitive p) x
  · exact (ratEval_continuous p).intervalIntegrable _ _

theorem rational_exp_poly_integral (c : ℚ) (p q : Polynomial ℚ)
    (h : q.derivative+Polynomial.C c*q=p) (s : ℝ) :
    (∫ u in (0:ℝ)..s,exp ((c:ℝ)*u)*ratEval p u)=
      exp ((c:ℝ)*s)*ratEval q s-ratEval q 0 := by
  have hderiv (x : ℝ) : HasDerivAt (fun u=>exp ((c:ℝ)*u)*ratEval q u)
      (exp ((c:ℝ)*x)*ratEval p x) x := by
    have he : HasDerivAt (fun u : ℝ => exp ((c:ℝ)*u)) (exp ((c:ℝ)*x)*(c:ℝ)) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (c:ℝ)).exp
    have hh := congrArg (fun r : Polynomial ℚ => ratEval r x) h
    simp only [ratEval_add, ratEval_mul, ratEval_C] at hh
    change ratEval q.derivative x + (c:ℝ)*ratEval q x = ratEval p x at hh
    rw [← hh]
    rw [show exp ((c:ℝ)*x) * (ratEval q.derivative x + (c:ℝ)*ratEval q x) =
      exp ((c:ℝ)*x)*(c:ℝ)*ratEval q x + exp ((c:ℝ)*x)*ratEval q.derivative x by ring]
    exact he.mul (ratEval_hasDerivAt q x)
  have hi : Continuous (fun u=>exp ((c:ℝ)*u)*ratEval p u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (ratEval_continuous p)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>hderiv x) (hi.intervalIntegrable (0:ℝ) s)
  simpa using hh

def greenNextA (A P Q : Polynomial ℚ) : Polynomial ℚ :=
  rationalPrimitive A-Polynomial.C ((rationalPrimitive A).eval 0)-Polynomial.C (Q.eval 0)-P

def greenNextB (B P Q : Polynomial ℚ) : Polynomial ℚ :=
  Q+Polynomial.C (P.eval 0)-rationalPrimitive B+Polynomial.C ((rationalPrimitive B).eval 0)

theorem green_next_degrees (n : ℕ) (A B P Q : Polynomial ℚ)
    (hA : A.natDegree≤n) (hB : B.natDegree≤n)
    (hP : P.natDegree≤n) (hQ : Q.natDegree≤n) :
    (greenNextA A P Q).natDegree≤n+1 ∧
    (greenNextB B P Q).natDegree≤n+1 := by
  have hIA := (rationalPrimitive_degree A).trans (Nat.add_le_add_right hA 1)
  have hIB := (rationalPrimitive_degree B).trans (Nat.add_le_add_right hB 1)
  constructor
  · unfold greenNextA
    apply (Polynomial.natDegree_sub_le _ _).trans
    simpa only [Polynomial.natDegree_sub_C] using max_le hIA (hP.trans (Nat.le_succ n))
  · unfold greenNextB
    rw [Polynomial.natDegree_add_C]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (by simpa only [Polynomial.natDegree_add_C] using max_le (hQ.trans (Nat.le_succ n)) hIB)

/-- Actual finite convolution step, with the same rational witnesses
available to the endpoint-jet proof. -/
theorem green_rational_step (n : ℕ) (A B P Q : Polynomial ℚ)
    (hgreen : ∀ s≥0,green (n+1) s=exp (s/2)*ratEval A s+exp (-s/2)*ratEval B s)
    (hPe : P.derivative+Polynomial.C (1:ℚ)*P=A)
    (hQe : Q.derivative+Polynomial.C (-1:ℚ)*Q=B) :
    ∀ s≥0,green (n+2) s=
      exp (s/2)*ratEval (greenNextA A P Q) s+
      exp (-s/2)*ratEval (greenNextB B P Q) s := by
  intro s hs
  let IA := rationalPrimitive A
  let IB := rationalPrimitive B
  let A' := greenNextA A P Q
  let B' := greenNextB B P Q
  change green (n+2) s=exp (s/2)*ratEval A' s+exp (-s/2)*ratEval B' s
  have hcA := ratEval_continuous A
  have hcB := ratEval_continuous B
  let fA (u : ℝ) := ratEval A u
  let fB (u : ℝ) := exp (-u)*ratEval B u
  let gA (u : ℝ) := exp u*ratEval A u
  let gB (u : ℝ) := ratEval B u
  have iA : IntervalIntegrable fA volume 0 s := hcA.intervalIntegrable _ _
  have iB : IntervalIntegrable fB volume 0 s :=
    ((Real.continuous_exp.comp continuous_neg).mul hcB).intervalIntegrable _ _
  have iC : IntervalIntegrable gA volume 0 s :=
    (Real.continuous_exp.mul hcA).intervalIntegrable _ _
  have iD : IntervalIntegrable gB volume 0 s := hcB.intervalIntegrable _ _
  have heq : (∫ u in (0:ℝ)..s,causalGreenOne (s-u)*green (n+1) u)=
    ∫ u in (0:ℝ)..s,exp (s/2)*(fA u+fB u)-exp (-s/2)*(gA u+gB u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc (0:ℝ) s := by simpa [uIcc_of_le hs] using hu
    simp only [causalGreenOne, if_pos (sub_nonneg.mpr hu'.2), hgreen u hu'.1]
    dsimp [fA,fB,gA,gB]
    rw [show (s-u)/2=s/2-u/2 by ring,Real.exp_sub,
      show -(s-u)/2= -s/2+u/2 by ring,Real.exp_add]
    have h2 : exp (-u)=exp (-u/2)*exp (-u/2) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : exp u=exp (u/2)*exp (u/2) := by rw [← Real.exp_add]; congr 1; ring
    rw [h2, h3, show (-u)/2 = -(u/2) by ring, Real.exp_neg]
    field_simp [Real.exp_ne_zero] <;> ring
  have hIAe : (∫ u in (0:ℝ)..s,fA u)=ratEval IA s-ratEval IA 0 :=
    rational_poly_integral A s
  have hIBe : (∫ u in (0:ℝ)..s,gB u)=ratEval IB s-ratEval IB 0 :=
    rational_poly_integral B s
  have hQe' : (∫ u in (0:ℝ)..s,fB u)=exp (-s)*ratEval Q s-ratEval Q 0 := by
    simpa [fB] using rational_exp_poly_integral (-1) B Q hQe s
  have hPe' : (∫ u in (0:ℝ)..s,gA u)=exp s*ratEval P s-ratEval P 0 := by
    simpa [gA] using rational_exp_poly_integral 1 A P hPe s
  change (if 0 ≤ s then ∫ u in (0:ℝ)..s,causalGreenOne (s-u)*green (n+1) u else 0) = _
  rw [if_pos hs,heq,
    intervalIntegral.integral_sub ((iA.add iB).const_mul _) ((iC.add iD).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add iA iB,intervalIntegral.integral_add iC iD,
    hIAe,hIBe,hQe',hPe']
  have hplus : exp (s/2)*exp (-s)=exp (-s/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hminus : exp (-s/2)*exp s=exp (s/2) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [A',B',greenNextA,greenNextB,ratEval_add,ratEval_sub,ratEval_C,ratEval_zero_point]
  calc
    _ = exp (s/2)*(ratEval IA s-((IA.eval 0 : ℚ) : ℝ)-((Q.eval 0 : ℚ) : ℝ))-
        exp (-s/2)*((-((P.eval 0 : ℚ) : ℝ))+ratEval IB s-((IB.eval 0 : ℚ) : ℝ))+
        (exp (s/2)*exp (-s))*ratEval Q s-
        (exp (-s/2)*exp s)*ratEval P s := by ring
    _ = _ := by rw [hplus,hminus]; ring

/-- Exponential-polynomial successor on the positive half-line. The
polynomials are rational, and the degree only increases by one. -/
theorem green_rational_modes (j : ℕ) (hj : 1≤j) :
    ∃ A B : Polynomial ℚ,A.natDegree≤j-1 ∧ B.natDegree≤j-1 ∧
      ∀ s≥0,green j s=exp (s/2)*ratEval A s+exp (-s/2)*ratEval B s := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,j=n+1 := ⟨j-1,by omega⟩
  clear hj
  induction n with
  | zero =>
    refine ⟨Polynomial.C 1,Polynomial.C (-1),by simp,by simp,?_⟩
    intro s hs
    simp [green,causalGreenOne,hs,sub_eq_add_neg,ratEval]
  | succ n ih =>
    obtain ⟨A,B,hA,hB,hgreen⟩ := ih
    obtain ⟨P,hP,hPe⟩ := exists_rational_exp_primitive (1:ℚ) one_ne_zero n A (by simpa using hA)
    obtain ⟨Q,hQ,hQe⟩ := exists_rational_exp_primitive (-1:ℚ) (by norm_num) n B (by simpa using hB)
    obtain ⟨hA',hB'⟩ := green_next_degrees n A B P Q (by simpa using hA) (by simpa using hB) hP hQ
    exact ⟨greenNextA A P Q,greenNextB B P Q,by simpa using hA',by simpa using hB',
      green_rational_step n A B P Q hgreen hPe hQe⟩

/-- Public expected-type adapter keeps the rational coefficient provenance. -/
theorem green_exponential_polynomial (j : ℕ) (hj : 1≤j) :
    ∃ A B : Polynomial ℚ,A.natDegree≤j-1 ∧ B.natDegree≤j-1 ∧
      ∀ s≥0,green j s=
      exp (s/2)*(A.map (algebraMap ℚ ℝ)).eval s+
      exp (-s/2)*(B.map (algebraMap ℚ ℝ)).eval s := by
  simpa only [ratEval] using green_rational_modes j hj

end Zeta23.Step4Compression.Native.S5
