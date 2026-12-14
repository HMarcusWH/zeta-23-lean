import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

noncomputable section
open Real Set MeasureTheory
open scoped BigOperators
namespace Zeta23.Step4Compression.Native.S5

/-- Right-value periodic Bernoulli weight, normalized by the factorial.
In particular the first weight at an integer is -1/2, not +1/2. -/
def normalizedBernoulli (k : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.bernoulli k).map (algebraMap ℚ ℝ)).eval (Int.fract x) /
    (k.factorial:ℝ)

private def bernoulliBase (k : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.bernoulli k).map (algebraMap ℚ ℝ)).eval x /
    (k.factorial:ℝ)

private def cellBernoulli (k n : ℕ) (x : ℝ) : ℝ :=
  bernoulliBase k (x-n)

private theorem bernoulliBase_continuous (k : ℕ) : Continuous (bernoulliBase k) :=
  ((Polynomial.bernoulli k).map (algebraMap ℚ ℝ)).continuous.div_const _

private theorem cellBernoulli_continuous (k n : ℕ) : Continuous (cellBernoulli k n) :=
  (bernoulliBase_continuous k).comp (continuous_id.sub continuous_const)

@[simp] theorem normalizedBernoulli_zero (x : ℝ) : normalizedBernoulli 0 x=1 := by
  simp [normalizedBernoulli,Polynomial.bernoulli_zero]

@[simp] theorem normalizedBernoulli_nat (k n : ℕ) :
    normalizedBernoulli k (n:ℝ)=bernoulliBase k 0 := by
  simp [normalizedBernoulli,bernoulliBase,Int.fract]

@[simp] theorem normalizedBernoulli_one_nat (n : ℕ) :
    normalizedBernoulli 1 (n:ℝ)= -(1/2:ℝ) := by
  simp [normalizedBernoulli, Polynomial.bernoulli_one, Int.fract]

private theorem bernoulliBase_endpoint (k : ℕ) :
    bernoulliBase (k+1) 1=bernoulliBase (k+1) 0+(if k=0 then 1 else 0) := by
  by_cases h : k=0
  · subst k
    simp [bernoulliBase,Polynomial.bernoulli_one]
    norm_num
  · have hn : k+1≠1 := by omega
    have he : (((Polynomial.bernoulli (k+1)).map (algebraMap ℚ ℝ)).eval 1)=
        ((Polynomial.bernoulli (k+1)).map (algebraMap ℚ ℝ)).eval 0 := by
      rw [Polynomial.eval_one_map,Polynomial.eval_zero_map,
        Polynomial.bernoulli_eval_one,Polynomial.bernoulli_eval_zero,
        bernoulli_eq_bernoulli'_of_ne_one hn]
    simp only [bernoulliBase,he,if_neg h,add_zero]

private theorem cellBernoulli_derivative (k n : ℕ) (x : ℝ) :
    HasDerivAt (cellBernoulli (k+1) n) (cellBernoulli k n x) x := by
  let p := (Polynomial.bernoulli (k+1)).map (algebraMap ℚ ℝ)
  let q := (Polynomial.bernoulli k).map (algebraMap ℚ ℝ)
  have he : p.derivative=Polynomial.C ((k:ℝ)+1)*q := by
    have hk : (k : Polynomial ℝ) + 1 = Polynomial.C ((k : ℝ) + 1) := by
      rw [Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast]
    simp only [p, q, Polynomial.derivative_map, Polynomial.derivative_bernoulli_add_one,
      Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast, Polynomial.map_one, hk]
  have hd := ((p.hasDerivAt (x-(n:ℝ))).comp x
    ((hasDerivAt_id x).sub (hasDerivAt_const x (n:ℝ)))).div_const
      (((k+1).factorial:ℕ):ℝ)
  refine hd.congr_deriv ?_
  simp only [sub_zero, mul_one]
  rw [he, Polynomial.eval_mul, Polynomial.eval_C]
  simp only [cellBernoulli, bernoulliBase, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, q]
  field_simp [show (k.factorial : ℝ) ≠ 0 by positivity,
    show (k : ℝ) + 1 ≠ 0 by positivity] <;> ring

private theorem cell_eq_periodic (k n : ℕ) (x : ℝ)
    (hx : x∈Ico (n:ℝ) ((n:ℝ)+1)) :
    cellBernoulli k n x=normalizedBernoulli k x := by
  have hf : Int.floor x = (n : ℤ) := Int.floor_eq_iff.mpr
    ⟨by simpa only [Int.cast_natCast] using hx.1,
     by simpa only [Int.cast_natCast] using hx.2⟩
  simp [cellBernoulli,bernoulliBase,normalizedBernoulli,Int.fract,hf]

/-- At the right endpoint, only B1 jumps; all higher Bernoulli weights
have the matching left/right endpoint values. -/
private theorem cell_upper_endpoint (k n : ℕ) (b : ℝ)
    (hn : (n:ℝ)≤b) (hb : b≤(n:ℝ)+1) :
    cellBernoulli (k+1) n b=
      normalizedBernoulli (k+1) b+
        (if b=(n:ℝ)+1 then if k=0 then 1 else 0 else 0) := by
  by_cases h : b=(n:ℝ)+1
  · rw [if_pos h,h]
    have hcast : (n:ℝ)+1=((n+1:ℕ):ℝ) := by push_cast; ring
    rw [hcast,normalizedBernoulli_nat]
    have he : ((n+1:ℕ):ℝ)-(n:ℝ)=1 := by push_cast; ring
    rw [cellBernoulli,he,bernoulliBase_endpoint]
  · rw [if_neg h,add_zero]
    exact cell_eq_periodic (k+1) n b ⟨hn,lt_of_le_of_ne hb h⟩

private theorem cell_lower_endpoint (k n : ℕ) :
    cellBernoulli k n (n:ℝ)=normalizedBernoulli k (n:ℝ) := by
  exact cell_eq_periodic k n _ ⟨le_rfl,by linarith⟩

/-- Integrability on a bounded cell is proved by equality off a single
endpoint to the continuous polynomial branch. No derivative of floor
or global periodic smoothness is used. -/
private theorem periodic_cell_integrable (k n : ℕ) (b : ℝ) (g : ℝ→ℝ)
    (hn : (n:ℝ)≤b) (hb : b≤(n:ℝ)+1)
    (hg : ContinuousOn g (Icc (n:ℝ) b)) :
    IntervalIntegrable (fun x=>normalizedBernoulli k x*g x) volume n b := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hn).2
  have hi : IntegrableOn (fun x => cellBernoulli k n x * g x) (Icc (n : ℝ) b) :=
    ((cellBernoulli_continuous k n).continuousOn.mul hg).integrableOn_compact
      isCompact_Icc
  have hcell := (intervalIntegrable_iff_integrableOn_Icc_of_le hn).2 hi
  refine ((intervalIntegrable_iff_integrableOn_Ico_of_le hn).1 hcell).congr_fun ?_
    measurableSet_Ico
  intro x hx
  change cellBernoulli k n x * g x = normalizedBernoulli k x * g x
  rw [cell_eq_periodic k n x ⟨hx.1, hx.2.trans_le hb⟩]

private theorem periodic_cell_integral_eq (k n : ℕ) (b : ℝ) (g : ℝ→ℝ)
    (hn : (n:ℝ)≤b) (hb : b≤(n:ℝ)+1) :
    (∫ x in (n:ℝ)..b,normalizedBernoulli k x*g x)=
      ∫ x in (n:ℝ)..b,cellBernoulli k n x*g x := by
  apply intervalIntegral.integral_congr_Ioo_of_le hn
  intro x hx
  change normalizedBernoulli k x * g x = cellBernoulli k n x * g x
  rw [cell_eq_periodic k n x ⟨hx.1.le, hx.2.trans_le hb⟩]

/-- Bounded-cell integration by parts with the genuine right-value seam.
A jump term is paid only for k=0 (primitive B1). -/
private theorem periodic_cell_ibp (k n : ℕ) (b : ℝ) (f g : ℝ→ℝ)
    (hn : (n:ℝ)≤b) (hb : b≤(n:ℝ)+1)
    (hf : ContinuousOn f (Icc (n:ℝ) b)) (hg : ContinuousOn g (Icc (n:ℝ) b))
    (hd : ∀ x∈Ioo (n:ℝ) b,HasDerivAt f (g x) x) :
    (∫ x in (n:ℝ)..b,normalizedBernoulli k x*f x)=
      normalizedBernoulli (k+1) b*f b-normalizedBernoulli (k+1) n*f n+
        (if b=(n:ℝ)+1 then if k=0 then f b else 0 else 0)-
      ∫ x in (n:ℝ)..b,normalizedBernoulli (k+1) x*g x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=cellBernoulli (k+1) n) (u':=cellBernoulli k n)
    (v:=f) (v':=g) (a:=(n:ℝ)) (b:=b)
    (cellBernoulli_continuous (k+1) n).continuousOn
    (by simpa only [Set.uIcc_of_le hn] using hf)
    (fun x _=>cellBernoulli_derivative k n x)
    (fun x hx=>hd x (by simpa [min_eq_left hn,max_eq_right hn] using hx))
    ((cellBernoulli_continuous k n).intervalIntegrable _ _)
    (hg.intervalIntegrable_of_Icc hn)
  rw [←periodic_cell_integral_eq (k+1) n b g hn hb,
    ←periodic_cell_integral_eq k n b f hn hb,
    cell_upper_endpoint k n b hn hb,cell_lower_endpoint (k+1) n] at h
  split_ifs at * <;> nlinarith only [h]

private theorem sum_Icc_insert_top (f : ℕ→ℝ) (l n : ℕ) (h : l≤n+1) :
    (∑ i ∈ Finset.Icc l (n+1),f i)=
      (∑ i ∈ Finset.Icc l n,f i)+f (n+1) := by
  classical
  have he : Finset.Icc l (n+1)=insert (n+1) (Finset.Icc l n) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [he,Finset.sum_insert (by simp)]
  ring

/-- Telescope a local formula over complete unit cells and the one actual
partial cell. Every integer jump is included exactly once. -/
private theorem real_endpoint_telescope (A B C J : ℝ→ℝ) (z : ℝ)
    (hz : 1≤z)
    (hcell : ∀ (n : ℕ),1≤n→(n:ℝ)≤z→∀ b : ℝ,
      (n:ℝ)≤b→b≤(n:ℝ)+1→b≤z→
      IntervalIntegrable A volume n b ∧ IntervalIntegrable C volume n b ∧
        (∫ x in (n:ℝ)..b,A x)=B b-B n+
          (if b=(n:ℝ)+1 then J b else 0)+(∫ x in (n:ℝ)..b,C x)) :
    IntervalIntegrable A volume 1 z ∧ IntervalIntegrable C volume 1 z ∧
      (∫ x in (1:ℝ)..z,A x)=B z-B 1+
        (∑ n ∈ Finset.Icc 2 (Nat.floor z),J n)+(∫ x in (1:ℝ)..z,C x) := by
  have hwhole : ∀ n : ℕ,1≤n→(n:ℝ)≤z→
      IntervalIntegrable A volume 1 n ∧ IntervalIntegrable C volume 1 n ∧
        (∫ x in (1:ℝ)..(n:ℝ),A x)=B n-B 1+
          (∑ k ∈ Finset.Icc 2 n,J k)+(∫ x in (1:ℝ)..(n:ℝ),C x) := by
    intro n hn
    obtain ⟨m,rfl⟩ : ∃ m : ℕ,n=m+1 := ⟨n-1,by omega⟩
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hmz
      have hnz : ((m+1:ℕ):ℝ)≤z := by
        have hcast : ((m+1:ℕ):ℝ)≤((m+1+1:ℕ):ℝ) := by exact_mod_cast (show m+1≤m+1+1 by omega)
        exact hcast.trans hmz
      obtain ⟨ha,hc,he⟩ := ih (by omega) hnz
      have hn1 : ((m+1+1:ℕ):ℝ)=((m+1:ℕ):ℝ)+1 := by push_cast; ring
      obtain ⟨ha',hc',he'⟩ := hcell (m+1) (by omega) hnz
        ((m+1+1:ℕ):ℝ) (by rw [hn1]; linarith) hn1.le hmz
      rw [if_pos hn1] at he'
      refine ⟨ha.trans ha',hc.trans hc',?_⟩
      rw [←intervalIntegral.integral_add_adjacent_intervals ha ha',
        ←intervalIntegral.integral_add_adjacent_intervals hc hc',he,he',
        sum_Icc_insert_top (fun k : ℕ=>J k) 2 (m+1) (by omega)]
      ring
  let N := Nat.floor z
  have hN1 : 1≤N := (Nat.le_floor_iff' (by norm_num : (1:ℕ)≠0)).mpr (by simpa using hz)
  have hN : (N:ℝ)≤z := Nat.floor_le (by linarith)
  have hzlt : z<(N:ℝ)+1 := Nat.lt_floor_add_one z
  obtain ⟨ha,hc,he⟩ := hwhole N hN1 hN
  obtain ⟨ha',hc',he'⟩ := hcell N hN1 hN z hN hzlt.le le_rfl
  rw [if_neg hzlt.ne] at he'
  refine ⟨ha.trans ha',hc.trans hc',?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals ha ha',
    ←intervalIntegral.integral_add_adjacent_intervals hc hc',he,he']
  ring

/-- Real-endpoint periodic integration by parts. The integer jump sum is
explicit, with the left integer excluded and the right integer included. -/
theorem periodic_bernoulli_ibp (k : ℕ) (z : ℝ) (f g : ℝ→ℝ) (hz : 1≤z)
    (hf : ContinuousOn f (Icc 1 z)) (hg : ContinuousOn g (Icc 1 z))
    (hd : ∀ x∈Ioo 1 z,HasDerivAt f (g x) x) :
    (∫ x in (1:ℝ)..z,normalizedBernoulli k x*f x)=
      normalizedBernoulli (k+1) z*f z-normalizedBernoulli (k+1) 1*f 1+
        (∑ n ∈ Finset.Icc 2 (Nat.floor z),if k=0 then f n else 0)-
      ∫ x in (1:ℝ)..z,normalizedBernoulli (k+1) x*g x := by
  let A (x : ℝ) := normalizedBernoulli k x*f x
  let B (x : ℝ) := normalizedBernoulli (k+1) x*f x
  let C (x : ℝ) := -(normalizedBernoulli (k+1) x*g x)
  let J (x : ℝ) := if k=0 then f x else 0
  have h := real_endpoint_telescope A B C J z hz (by
    intro n hn hnz b hnb hb hbz
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    have hsub : Icc (n:ℝ) b⊆Icc 1 z :=
      fun x hx=>⟨hn'.trans hx.1,hx.2.trans hbz⟩
    have hsub' : Ioo (n:ℝ) b⊆Ioo 1 z :=
      fun x hx=>⟨hn'.trans_lt hx.1,hx.2.trans_le hbz⟩
    refine ⟨periodic_cell_integrable k n b f hnb hb (hf.mono hsub),
      (periodic_cell_integrable (k+1) n b g hnb hb (hg.mono hsub)).neg,?_⟩
    dsimp [A,B,C,J]
    rw [intervalIntegral.integral_neg,←sub_eq_add_neg]
    exact periodic_cell_ibp k n b f g hnb hb (hf.mono hsub) (hg.mono hsub)
      (fun x hx=>hd x (hsub' hx)))
  have he := h.2.2
  dsimp [A,B,C,J] at he
  rw [intervalIntegral.integral_neg,←sub_eq_add_neg] at he
  exact he

/-- Exact Euler–Maclaurin on a real endpoint for every positive order.
The finite derivative chain is the actual closed-interval smoothness
data: F 0 is f, F (k+1) differentiates F k on the interior, and every jet
through m is continuous to both endpoints. No derivative of floor is taken.
Even order 2j gives the required negative remainder sign. -/
theorem em_real_endpoint (m : ℕ) (z : ℝ) (F : ℕ→ℝ→ℝ)
    (hm : 1≤m) (hz : 1≤z)
    (hc : ∀ k≤m,ContinuousOn (F k) (Icc 1 z))
    (hd : ∀ k<m,∀ x∈Ioo 1 z,HasDerivAt (F k) (F (k+1) x) x) :
    (∑ k ∈ Finset.Icc 1 (Nat.floor z),F 0 k)=
      (∫ x in (1:ℝ)..z,F 0 x)+F 0 1+
      (∑ k ∈ Finset.Icc 1 m,(-1:ℝ)^k*
        (normalizedBernoulli k z*F (k-1) z-normalizedBernoulli k 1*F (k-1) 1))+
      (-1:ℝ)^(m+1)*(∫ x in (1:ℝ)..z,normalizedBernoulli m x*F m x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m=0
    · subst m
      have h := periodic_bernoulli_ibp 0 z (F 0) (F 1) hz
        (hc 0 (by omega)) (hc 1 le_rfl) (hd 0 (by omega))
      simp only [normalizedBernoulli_zero,one_mul,if_true] at h
      have hN : 1≤Nat.floor z :=
        (Nat.le_floor_iff' (by norm_num : (1:ℕ)≠0)).mpr (by simpa using hz)
      have hs : Finset.Icc 1 (Nat.floor z)=insert 1 (Finset.Icc 2 (Nat.floor z)) := by
        ext n
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      rw [hs,Finset.sum_insert (by simp)]
      norm_num [Finset.Icc_self]
      linarith only [h]
    · have hm' : 1≤m := by omega
      have hp := ih hm' (fun k hk=>hc k (by omega))
        (fun k hk=>hd k (by omega))
      have hI := periodic_bernoulli_ibp m z (F m) (F (m+1)) hz
        (hc m (by omega)) (hc (m+1) le_rfl) (hd m (by omega))
      simp only [h,if_false,Finset.sum_const_zero,add_zero] at hI
      rw [hp,hI,sum_Icc_insert_top _ 1 m (by omega)]
      simp only [Nat.add_sub_cancel,pow_succ]
      ring

end Zeta23.Step4Compression.Native.S5
