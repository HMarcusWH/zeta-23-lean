import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.Step4Compression.Native.S5Prefix.SignedPrefix
import Zeta23.Step4Compression.Native.S5Prefix.GreenPowers
import Zeta23.Step4Compression.Native.S5.LocalCost

noncomputable section
open Real Set MeasureTheory Finset
open scoped BigOperators ArithmeticFunction.Moebius
open Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5Prefix

/-- Swap the finite long-factor triangle to its actual cofactor intervals.
The lower bound is strict, including when A/k is an integer; the upper
bound is inclusive. Cofactor 1 contributes zero by log 1. -/
theorem long_mobius_cofactor_reindex (j : ℕ) (α X t : ℝ)
    (hX : 0<X) (ht : t≤log X) :
    longMobius j α X t =
      ∑ k ∈ Icc 2 (cofactorCutoff α X), (log k / sqrt k) *
        ∑ m ∈ Icc (Nat.floor (lowerCutoff α X k)+1) (Nat.floor (exp t/k)),
          (ArithmeticFunction.moebius m:ℝ)*
            (green j (t-log ((m*k:ℕ):ℝ))/sqrt m) := by
  classical
  let N := Nat.floor (exp t)
  let M := cutoff α X
  let K := cofactorCutoff α X
  let A := firstScale X
  let R := Finset.Icc (M+1) N
  let C := Finset.Icc 1 (max N K)
  let F (m k : ℕ) : ℝ :=
    (ArithmeticFunction.moebius m:ℝ)*log k/sqrt ((m*k:ℕ):ℝ)*green j (t-log ((m*k:ℕ):ℝ))
  have he : exp t≤X := by simpa [Real.exp_log hX] using Real.exp_le_exp.mpr ht
  have hN : (N:ℝ)≤exp t := Nat.floor_le (exp_nonneg _)
  have hK (m k : ℕ) (hm : m∈R) (hk : 0<k) (hp : m*k≤N) : k≤K := by
    have hm' : ((M+1:ℕ):ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hprod : (m:ℝ)*k≤N := by exact_mod_cast hp
    apply (Nat.le_floor_iff' hk.ne').mpr
    apply (le_div_iff₀ (by positivity : 0<((M+1:ℕ):ℝ))).mpr
    have hh := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg k : (0:ℝ)≤k)
    nlinarith only [hh,hprod,hN,he]
  have hrow (m : ℕ) (hm : m∈R) :
      Finset.Icc 1 (N/m) = C.filter (fun k=>m*k≤N) := by
    have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    ext k
    simp only [C,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨hk,hkd⟩
      have hp : m*k≤N := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm0).mp hkd
      have hkN : k≤N := calc
        k = 1*k := by simp
        _ ≤ m*k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ N := hp
      exact ⟨⟨hk,hkN.trans (le_max_left _ _)⟩,hp⟩
    · rintro ⟨⟨hk,_⟩,hp⟩
      exact ⟨hk,(Nat.le_div_iff_mul_le hm0).mpr (by simpa [Nat.mul_comm] using hp)⟩
  have hcol (k : ℕ) (hk : k∈Finset.Icc 2 K) :
      R.filter (fun m=>m*k≤N ∧ A<((m*k:ℕ):ℝ)) =
        Finset.Icc (Nat.floor (lowerCutoff α X k)+1) (Nat.floor (exp t/k)) := by
    have hk0 : 0<k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkR : 0<(k:ℝ) := by exact_mod_cast hk0
    ext m
    simp only [R,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm,hmu⟩,hp,hA⟩
      have hm0 : 0 < m := by omega
      have hmR : (M:ℝ) < m := by exact_mod_cast (show M < m by omega)
      have hA' : A/(k:ℝ) < m := by
        apply (div_lt_iff₀ hkR).mpr
        exact_mod_cast hA
      have hl : lowerCutoff α X k < m := max_lt_iff.mpr ⟨hmR,hA'⟩
      have hprod : (m:ℝ)*k≤N := by exact_mod_cast hp
      exact ⟨Nat.succ_le_of_lt ((Nat.floor_lt' hm0.ne').mpr hl),
        (Nat.le_floor_iff' hm0.ne').mpr ((le_div_iff₀ hkR).mpr (hprod.trans hN))⟩
    · rintro ⟨hm,hu⟩
      have hm0 : 0 < m := by omega
      have hl : lowerCutoff α X k < m :=
        (Nat.floor_lt' hm0.ne').mp (by omega)
      have hmax := max_lt_iff.mp hl
      have hmM : M < m := by exact_mod_cast hmax.1
      have hA : A<((m*k:ℕ):ℝ) := by
        simpa [Nat.cast_mul] using (div_lt_iff₀ hkR).mp hmax.2
      have hprod : ((m*k:ℕ):ℝ)≤exp t := by
        simpa [Nat.cast_mul] using
          (le_div_iff₀ hkR).mp ((Nat.le_floor_iff' hm0.ne').mp hu)
      have hp : m*k≤N := (Nat.le_floor_iff' (Nat.mul_ne_zero hm0.ne' hk0.ne')).mpr hprod
      have hmu : m≤N := calc
        m = m*1 := by simp
        _ ≤ m*k := Nat.mul_le_mul_left _ (by omega)
        _ ≤ N := hp
      exact ⟨⟨by omega,hmu⟩,hp,hA⟩
  calc
    longMobius j α X t =
        ∑ m ∈ R,∑ k ∈ C,if m*k≤N ∧ A<((m*k:ℕ):ℝ) then F m k else 0 := by
      unfold longMobius
      apply Finset.sum_congr rfl
      intro m hm
      rw [hrow m hm,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hp : m*k≤N <;> simp [hp,F,A]
    _ = ∑ k ∈ C,∑ m ∈ R,if m*k≤N ∧ A<((m*k:ℕ):ℝ) then F m k else 0 :=
      Finset.sum_comm
    _ = ∑ k ∈ Icc 2 K,∑ m ∈ R,if m*k≤N ∧ A<((m*k:ℕ):ℝ) then F m k else 0 := by
      symm
      apply Finset.sum_subset
      · intro k hk
        have h := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega,h.2.trans (le_max_right _ _)⟩
      · intro k hk hnot
        have hkc := Finset.mem_Icc.mp hk
        apply Finset.sum_eq_zero
        intro m hm
        by_cases hp : m*k≤N ∧ A<((m*k:ℕ):ℝ)
        · have hkK := hK m k hm (by omega) hp.1
          have hk1 : k=1 := by
            by_contra hn
            exact hnot (Finset.mem_Icc.mpr ⟨by omega,hkK⟩)
          simp [hk1,F]
        · rw [if_neg hp]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.sum_filter,hcol k hk,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [F]
      rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m)]
      ring

/-- Shift a finite interval to a consecutive range without duplicating
either endpoint. -/
theorem sum_interval_shift (f : ℕ→ℝ) (l u : ℕ) (h : l≤u) :
    (∑ i ∈ Finset.range (u-l+1),f (l+i))=∑ m ∈ Icc l u,f m := by
  classical
  apply Finset.sum_bij (fun i _=>l+i)
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ k _ hik
    omega
  · intro m hm
    have hmem := Finset.mem_Icc.mp hm
    exact ⟨m-l,Finset.mem_range.mpr (by omega),by omega⟩
  · intros
    rfl

theorem prefix_max_bdd (α X : ℝ) (k : ℕ) :
    BddAbove (insert 0 {a : ℝ | ∃ u : ℕ, lowerCutoff α X k≤u ∧
      (u:ℝ)≤X/k ∧ a=|signedPrefix (lowerCutoff α X k) u|}) := by
  classical
  let L := lowerCutoff α X k
  let U := Nat.floor (X/k)
  let B := ∑ m ∈ Icc (Nat.floor L+1) U, |(ArithmeticFunction.moebius m:ℝ)|
  refine ⟨B,?_⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|ha
  · exact Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  · obtain ⟨u,huL,huX,rfl⟩ := ha
    have hu : u≤U := by
      by_cases h : u=0
      · simp [h]
      · exact (Nat.le_floor_iff' h).mpr huX
    unfold signedPrefix
    calc
      _ ≤ ∑ m ∈ Icc (Nat.floor L+1) u, |(ArithmeticFunction.moebius m:ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ B := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2.trans hu⟩
        · intros
          exact abs_nonneg _

theorem prefix_max_nonneg (α X : ℝ) (k : ℕ) : 0≤prefixMax α X k :=
  le_csSup (prefix_max_bdd α X k) (Set.mem_insert _ _)

theorem signed_prefix_le_max (α X : ℝ) (k u : ℕ)
    (hl : lowerCutoff α X k≤u) (hu : (u:ℝ)≤X/k) :
    |signedPrefix (lowerCutoff α X k) u|≤prefixMax α X k := by
  apply le_csSup (prefix_max_bdd α X k)
  exact Set.mem_insert_of_mem _ ⟨u,hl,hu,rfl⟩

theorem lower_cutoff_pos (α X : ℝ) (k : ℕ) (hα : α<1) (hX : admissibleX X) :
    0<lowerCutoff α X k := by
  have hA : 1≤firstScale X := by linarith [hX.2]
  have hpow : 1≤(firstScale X)^(1-α) := Real.one_le_rpow hA (by linarith)
  have hm : 1≤cutoff α X := (Nat.le_floor_iff' (by norm_num : (1:ℕ)≠0)).mpr (by simpa using hpow)
  exact (by exact_mod_cast (show 0<cutoff α X by omega) : 0<(cutoff α X:ℝ)).trans_le (le_max_left _ _)

/-- Apply Abel to the actual Möbius prefix, not to an unsigned prefix of
a different observable. The weight decreases because both its causal Green
factor and its inverse square-root factor decrease. -/
theorem actual_cofactor_abel_bound (j : ℕ) (α X t : ℝ) (k : ℕ)
    (hj : 1≤j) (hα : α<1) (hX : admissibleX X) (hk : 2≤k)
    (ht : t∈Set.Icc (log (firstScale X)) (log X)) :
    |∑ m ∈ Icc (Nat.floor (lowerCutoff α X k)+1) (Nat.floor (exp t/k)),
      (ArithmeticFunction.moebius m:ℝ)*(green j (t-log ((m*k:ℕ):ℝ))/sqrt m)|≤
      green j (log X-log (firstScale X))*normalizedPrefix α X k := by
  let L := lowerCutoff α X k
  let l := Nat.floor L+1
  let u := Nat.floor (exp t/k)
  let w := log X-log (firstScale X)
  let B := prefixMax α X k
  have hL : 0<L := lower_cutoff_pos α X k hα hX
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hB : 0≤B := prefix_max_nonneg α X k
  obtain ⟨_,_,hgreen,hmono⟩ := causal_green_nonneg_monotone j hj
  have hl : L<l := by
    simpa only [l, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one L
  change |∑ m ∈ Icc l u, (ArithmeticFunction.moebius m:ℝ)*
      (green j (t-log ((m*k:ℕ):ℝ))/sqrt m)|≤green j w*(B/sqrt L)
  by_cases hlu : l≤u
  · let n := u-l
    let a (i : ℕ) := (ArithmeticFunction.moebius (l+i):ℝ)
    let v (i : ℕ) := green j (t-log (((l+i)*k:ℕ):ℝ))/sqrt ((l+i:ℕ):ℝ)
    have hshift : (∑ m ∈ Icc l u,(ArithmeticFunction.moebius m:ℝ)*
        (green j (t-log ((m*k:ℕ):ℝ))/sqrt m))=∑ i ∈ Finset.range (n+1),a i*v i := by
      symm
      exact sum_interval_shift
        (fun m => (ArithmeticFunction.moebius m:ℝ) *
          (green j (t-log ((m*k:ℕ):ℝ))/sqrt m)) l u hlu
    rw [hshift]
    have hv (i : ℕ) : 0≤v i := div_nonneg (hgreen _) (sqrt_nonneg _)
    have hvm (i : ℕ) (_hi : i<n) : v (i+1)≤v i := by
      have hmi : 0<l+i := by dsimp [l]; omega
      have hmR : 0<((l+i:ℕ):ℝ) := by exact_mod_cast hmi
      have hp : (0:ℝ)<(((l+i)*k:ℕ):ℝ) := by positivity
      have hp' : (((l+i)*k:ℕ):ℝ)≤(((l+(i+1))*k:ℕ):ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right k (by omega : l+i≤l+(i+1))
      have hh := hmono (sub_le_sub_left (Real.log_le_log hp hp') t)
      dsimp [v]
      calc
        _ ≤ green j (t-log (((l+i)*k:ℕ):ℝ))/sqrt ((l+(i+1):ℕ):ℝ) :=
          div_le_div_of_nonneg_right hh (sqrt_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left (hgreen _) (sqrt_pos.2 hmR)
          (Real.sqrt_le_sqrt (by exact_mod_cast (show l+i≤l+(i+1) by omega)))
    have hp (r : ℕ) (hr : r≤n+1) : |«prefix» a r|≤B := by
      by_cases hr0 : r=0
      · simp [hr0,«prefix»,hB]
      · let e := l+r-1
        have he : l≤e := by dsimp [e]; omega
        have heu : e≤u := by dsimp [e,n] at *; omega
        have heL : L≤e := hl.le.trans (by exact_mod_cast he)
        have hU : (u:ℝ)≤exp t/k := Nat.floor_le (by positivity)
        have heX : (e:ℝ)≤X/k := calc
          _ ≤ (u:ℝ) := by exact_mod_cast heu
          _ ≤ exp t/k := hU
          _ ≤ X/k := div_le_div_of_nonneg_right
            (by simpa [Real.exp_log hX0] using Real.exp_le_exp.mpr ht.2) hk0.le
        have hpre : «prefix» a r=signedPrefix L e := by
          unfold «prefix» signedPrefix
          have hlen : e-l+1=r := by dsimp [e]; omega
          simpa [a,l,hlen] using sum_interval_shift (fun m=>(ArithmeticFunction.moebius m:ℝ)) l e he
        rw [hpre]
        exact signed_prefix_le_max α X k e heL heX
    have hab := (finite_abel_prefix_max_bound a v n B hB (hv n) hvm hp).2
    have hlA : firstScale X < ((l*k:ℕ):ℝ) := by
      have hh : firstScale X/(k:ℝ)<l := (le_max_right _ _).trans_lt hl
      simpa [Nat.cast_mul] using (div_lt_iff₀ hk0).mp hh
    have hg : green j (t-log ((l*k:ℕ):ℝ))≤green j w := by
      apply hmono
      have hlog := Real.log_le_log (by linarith [hX.2] : 0<firstScale X) hlA.le
      linarith [ht.2]
    have hv0 : v 0≤green j w/sqrt L := by
      dsimp [v]
      exact (div_le_div_of_nonneg_right hg (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (hgreen _) (sqrt_pos.2 hL) (sqrt_le_sqrt hl.le))
    calc
      _ ≤ B*v 0 := hab
      _ ≤ B*(green j w/sqrt L) := mul_le_mul_of_nonneg_left hv0 hB
      _ = _ := by ring
  · have hempty : Finset.Icc l u=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      exact hlu ((Finset.mem_Icc.mp hm).1.trans (Finset.mem_Icc.mp hm).2)
    rw [hempty,Finset.sum_empty,abs_zero]
    exact mul_nonneg (hgreen _) (div_nonneg hB (sqrt_nonneg _))

/-- Actual long-field pointwise bound, S5.P03. All cofactor intervals
come from the original finite longMobius definition. -/
theorem actual_long_mobius_prefix_bound (j : ℕ) (α X t : ℝ)
    (hj : 1≤j) (_hα0 : 0<α) (hα : α<1) (hX : admissibleX X)
    (ht : t∈Set.Icc (log (firstScale X)) (log X)) :
    |longMobius j α X t|≤green j (log X-log (firstScale X))*
      ∑ k ∈ Icc 2 (cofactorCutoff α X),log k/sqrt k*normalizedPrefix α X k := by
  rw [long_mobius_cofactor_reindex j α X t ((Real.exp_pos _).trans_le hX.1) ht.2,
    Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have hk2 := (Finset.mem_Icc.mp hk).1
  have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have hn : 0≤log k/sqrt k := div_nonneg (Real.log_nonneg hk1) (sqrt_nonneg _)
  rw [abs_mul,abs_of_nonneg hn]
  have hh := mul_le_mul_of_nonneg_left (actual_cofactor_abel_bound j α X t k hj hα hX hk2 ht) hn
  nlinarith only [hh]

end Zeta23.Step4Compression.Native.S5Prefix
