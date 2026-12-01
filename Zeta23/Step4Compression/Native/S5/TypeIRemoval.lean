import Zeta23.Step4Compression.Native.S5.SamplingDefinitions
import Zeta23.Step4Compression.Native.S5.MobiusFactorization
import Zeta23.Step4Compression.Native.S5.LocalVolterra
import Zeta23.Step4Compression.Native.S5.GreenPolynomial

noncomputable section
open Real Set Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace Zeta23.Step4Compression.Native.S5

private theorem floor_div_nat_exact (x : ℝ) (hx : 0≤x) (m : ℕ) (hm : 0<m) :
    Nat.floor (x/m)=Nat.floor x/m := by
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  constructor
  · apply (le_div_iff₀ hm').mpr
    have h := Nat.div_mul_le_self (Nat.floor x) m
    exact (by exact_mod_cast h : ((Nat.floor x/m:ℕ):ℝ)*m≤(Nat.floor x:ℝ)).trans (Nat.floor_le hx)
  · apply (div_lt_iff₀ hm').mpr
    have hn : Nat.floor x < (Nat.floor x/m+1)*m := by
      have hh := Nat.mod_lt (Nat.floor x) hm
      have he := Nat.mod_add_div (Nat.floor x) m
      omega
    have hcast : ((Nat.floor x:ℝ)+1)≤((Nat.floor x/m:ℕ):ℝ)*m+m := by
      have h := Nat.succ_le_of_lt hn
      exact_mod_cast h
    linarith [Nat.lt_floor_add_one x]

private theorem interval_split (N M : ℕ) (h : M≤N) (f : ℕ→ℝ) :
    (∑ i ∈ Finset.Icc 1 N,f i)=
      (∑ i ∈ Finset.Icc 1 M,f i)+∑ i ∈ Finset.Icc (M+1) N,f i := by
  classical
  have he : Finset.Icc 1 N=Finset.Icc 1 M∪Finset.Icc (M+1) N := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_union]
    omega
  rw [he,Finset.sum_union]
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [Finset.mem_Icc] at hi hj
  omega

private theorem cutoff_le_firstScale (α X : ℝ) (hα : 0<α) (hα1 : α<1)
    (hX : admissibleX X) : (cutoff α X:ℝ)≤firstScale X := by
  have ha : 1≤firstScale X := by linarith [hX.2]
  unfold cutoff
  apply (Nat.floor_le (by positivity)).trans
  calc
    _ ≤ firstScale X^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by linarith)
    _ = _ := Real.rpow_one _

/-- Finite Möbius divisor triangle with a fixed small cutoff. All earlier
terms through the real left endpoint are removed, including its seam. -/
theorem small_divisor_exact_split (j : ℕ) (α X t : ℝ)
    (hα : 0<α) (hα1 : α<1) (hX : admissibleX X)
    (ht : t∈Icc (log(firstScale X)) (log X)) :
    localRamp j X t=longMobius j α X t+smallFull j α X t-smallEarlier j α X t := by
  classical
  let A := firstScale X
  let M := cutoff α X
  let N := Nat.floor (exp t)
  let N₀ := Nat.floor A
  let f (m k : ℕ) := (ArithmeticFunction.moebius m:ℝ)*log (k:ℝ)/
    sqrt ((m*k:ℕ):ℝ)*green j (t-log ((m*k:ℕ):ℝ))
  have hA : 0<A := by dsimp [A]; linarith [hX.2]
  have hAt : A≤exp t := by rw [←Real.exp_log hA]; exact Real.exp_le_exp.mpr ht.1
  have hN : N₀≤N := Nat.floor_mono hAt
  have hM : M≤N := by
    by_cases hm : M=0
    · simp [hm]
    · exact (Nat.le_floor_iff' hm).mpr
        ((cutoff_le_firstScale α X hα hα1 hX).trans hAt)
  have hsmall : smallFull j α X t=∑ m ∈ Finset.Icc 1 M,∑ k ∈ Finset.Icc 1 (N/m),f m k := by
    unfold smallFull greenSampling
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : 0<m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hm' : 0<(m:ℝ) := by exact_mod_cast hm0
    rw [floor_div_nat_exact (exp t) (exp_nonneg _) m hm0,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k from by have := (Finset.mem_Icc.mp hk).1; omega)
    have hlog : log(exp t/m)-log k=t-log ((m*k:ℕ):ℝ) := by
      rw [Real.log_div (Real.exp_ne_zero _) hm'.ne',Real.log_exp,Nat.cast_mul,
        Real.log_mul hm'.ne' hk0.ne']
      ring
    rw [hlog]
    dsimp [f]
    rw [Nat.cast_mul,Real.sqrt_mul hm'.le]
    ring
  have hinner (m : ℕ) (hm : m∈Finset.Icc 1 M) :
      (∑ k ∈ Finset.Icc 1 (N/m),if A<((m*k:ℕ):ℝ) then f m k else 0)=
        (∑ k ∈ Finset.Icc 1 (N/m),f m k)-∑ k ∈ Finset.Icc 1 (N₀/m),f m k := by
    have hm0 : 0<m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hdiv : N₀/m≤N/m := Nat.div_le_div_right hN
    have hiff (k : ℕ) (hk : k∈Finset.Icc 1 (N/m)) :
        ¬A<((m*k:ℕ):ℝ) ↔ k≤N₀/m := by
      have hk0 : 0<k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [not_lt,←Nat.le_floor_iff' (Nat.mul_ne_zero hm0.ne' hk0.ne')]
      simpa [N₀,Nat.mul_comm] using (Nat.le_div_iff_mul_le hm0).symm
    let S := Finset.Icc 1 (N/m)
    have hfilter : S.filter (fun k=>¬A<((m*k:ℕ):ℝ))=Finset.Icc 1 (N₀/m) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk,hh⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,(hiff k hk).mp hh⟩
      · intro hk
        have hks : k∈S := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2.trans hdiv⟩
        exact ⟨hks,(hiff k hks).mpr (Finset.mem_Icc.mp hk).2⟩
    rw [←hfilter,Finset.sum_filter]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : A<((m*k:ℕ):ℝ) <;> simp [h]
  rw [local_mobius_factorization]
  change (∑ m ∈ Finset.Icc 1 N,∑ k ∈ Finset.Icc 1 (N/m),
      if A<((m*k:ℕ):ℝ) then f m k else 0)=_
  rw [interval_split N M hM]
  rw [hsmall]
  have hs : (∑ m ∈ Finset.Icc 1 M,∑ k ∈ Finset.Icc 1 (N/m),
      if A<((m*k:ℕ):ℝ) then f m k else 0)=
      (∑ m ∈ Finset.Icc 1 M,∑ k ∈ Finset.Icc 1 (N/m),f m k)-
      smallEarlier j α X t := by
    unfold smallEarlier
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    exact hinner
  rw [hs]
  change _+longMobius j α X t=_
  ring

/-- The actual space is stable under every fixed shift and scalar. -/
theorem background_shift_scale (j : ℕ) (B : ℝ→ℝ) (r c : ℝ)
    (hB : background j B) : background j (fun t=>r*B(t-c)) := by
  obtain ⟨p,q,hp,hq,h⟩ := hB
  let L : Polynomial ℝ := Polynomial.X-Polynomial.C c
  have hL : L.natDegree≤1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hdeg (P : Polynomial ℝ) : (P.comp L).natDegree≤P.natDegree := by
    apply (Polynomial.natDegree_comp_le _ _).trans
    simpa using Nat.mul_le_mul_left P.natDegree hL
  refine ⟨Polynomial.C (r*exp(-c/2))*p.comp L,
    Polynomial.C (r*exp(c/2))*q.comp L,
    (Polynomial.natDegree_C_mul_le _ _).trans ((hdeg p).trans hp),
    (Polynomial.natDegree_C_mul_le _ _).trans ((hdeg q).trans hq),?_⟩
  intro t
  rw [h,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,
    Polynomial.eval_comp,Polynomial.eval_comp]
  simp only [L,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [show (t-c)/2=t/2+(-c/2) by ring,Real.exp_add,
    show -(t-c)/2= -t/2+c/2 by ring,Real.exp_add]
  ring

/-- Every earlier small-divisor term is an entire legal background on
the actual observation interval. No earlier-history error is dropped. -/
theorem small_earlier_background (j : ℕ) (α X : ℝ) (hj : 1≤j) :
    ∃ B : ℝ→ℝ,background j B ∧
      ∀ t≥log(firstScale X),0<firstScale X→smallEarlier j α X t=B t := by
  obtain ⟨p,q,hp,hq,hgreen⟩ := green_rational_modes j hj
  let G (t : ℝ) := exp(t/2)*ratEval p t+exp(-t/2)*ratEval q t
  have hG : background j G := by
    refine ⟨p.map (algebraMap ℚ ℝ),q.map (algebraMap ℚ ℝ),?_,?_,fun _=>rfl⟩
    · exact (Polynomial.natDegree_map_le _ _).trans (by omega)
    · exact (Polynomial.natDegree_map_le _ _).trans (by omega)
  let F (m k : ℕ) (t : ℝ) := (ArithmeticFunction.moebius m:ℝ)*log (k:ℝ)/
    sqrt ((m*k:ℕ):ℝ)*G (t-log ((m*k:ℕ):ℝ))
  let B (t : ℝ) := ∑ m ∈ Finset.Icc 1 (cutoff α X),
    ∑ k ∈ Finset.Icc 1 (Nat.floor(firstScale X)/m),F m k t
  refine ⟨B,background_finset_sum j _ _ (fun m hm=>background_finset_sum j _ _
    (fun k hk=>background_shift_scale j G _ _ hG)),?_⟩
  intro t ht hA
  unfold smallEarlier B
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro k hk
  have hm0 : 0<m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hk0 : 0<k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hmk : m*k≤Nat.floor(firstScale X) := by
    have h := (Nat.le_div_iff_mul_le hm0).mp (Finset.mem_Icc.mp hk).2
    simpa [Nat.mul_comm] using h
  have hmk' : ((m*k:ℕ):ℝ)≤firstScale X :=
    (by exact_mod_cast hmk : ((m*k:ℕ):ℝ)≤(Nat.floor(firstScale X):ℝ)).trans (Nat.floor_le hA.le)
  have hlog := (Real.log_le_log (by positivity : 0<((m*k:ℕ):ℝ)) hmk').trans ht
  dsimp [F,G]
  rw [hgreen _ (sub_nonneg.mpr hlog)]

end Zeta23.Step4Compression.Native.S5
