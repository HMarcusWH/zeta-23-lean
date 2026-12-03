import Zeta23.Step4Compression.Weighted.S1.CountingDefinitions

/-! The direction MassInf → CountRich is proved by a summable dyadic
majorant. No converse or prime-distribution hypothesis is used. -/
noncomputable section
open Finset Filter Real
open scoped BigOperators Topology
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Weighted.S1

private theorem massWeight_nonneg (G : Set Nat.Primes) (p : Nat.Primes) :
    0 ≤ MassWeight G p := by
  classical
  have hp : (1:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.one_lt.le
  unfold MassWeight
  split_ifs
  · exact div_nonneg (Real.log_nonneg hp) (Nat.cast_nonneg _)
  · exact le_rfl

/-- A finite family of distinct genuine prime labels in G, below X,
has at most the count used in CountRich. -/
private theorem card_le_count (G : Set Nat.Primes) (t : Finset Nat.Primes) (X : ℕ)
    (h : ∀ p ∈ t, p ∈ G ∧ (p:ℕ) ≤ X) :
    t.card ≤ primeCountBelow G X := by
  classical
  let f : Nat.Primes → ℕ := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  rw [← Finset.card_image_of_injective t hf]
  unfold primeCountBelow
  apply Finset.card_le_card
  intro n hn
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h p hp).2),
    p,rfl,(h p hp).1⟩

theorem massInf_implies_countRich (G : Set Nat.Primes) (hG : MassInf G) :
    CountRich G := by
  classical
  by_contra h
  unfold CountRich at h
  push_neg at h
  obtain ⟨ε,hε,hε1,B,hB⟩ := h
  let C : ℝ := (max B 2:ℕ)+1
  have hC : 1 ≤ C := by
    dsimp [C]
    have hcast : 0 ≤ ((max B 2:ℕ):ℝ) := Nat.cast_nonneg _
    linarith
  have count (X : ℕ) (hX : 1 ≤ X) :
      (primeCountBelow G X:ℝ) ≤ C*(X:ℝ)^(1-ε) := by
    have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hpow : 1 ≤ (X:ℝ)^(1-ε) := by
      calc
        1 = (X:ℝ)^(0:ℝ) := (Real.rpow_zero _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hε1])
    by_cases hlate : max B 2 ≤ X
    · exact (hB X hlate).le.trans (by
        conv_lhs => rw [← one_mul ((X:ℝ)^(1-ε))]
        exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hcard : primeCountBelow G X ≤ X+1 := by
        unfold primeCountBelow
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      have hCX : (primeCountBelow G X:ℝ) ≤ C := by
        dsimp [C]
        exact_mod_cast (show primeCountBelow G X ≤ max B 2+1 by omega)
      exact hCX.trans (by simpa using mul_le_mul_of_nonneg_left hpow (show 0 ≤ C by linarith))
  let r : ℝ := (2:ℝ)^(-ε/2)
  let A : ℝ := (2/ε)*C*(2:ℝ)^(1-ε)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsum : Summable (fun n : ℕ => A*r^n) :=
    (summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hr0])).mul_left A
  have shell (t : Finset Nat.Primes) (n : ℕ)
      (ht : ∀ p ∈ t, p∈G ∧ 2^n ≤ (p:ℕ) ∧ (p:ℕ)<2^(n+1)) :
      ∑ p ∈ t, MassWeight G p ≤ A*r^n := by
    have hnpos : 0 < (2:ℝ)^n := by positivity
    have hcards : (t.card:ℝ) ≤ C*((2^(n+1):ℕ):ℝ)^(1-ε) :=
      (by exact_mod_cast card_le_count G t (2^(n+1)) (fun p hp => ⟨(ht p hp).1,(ht p hp).2.2.le⟩) :
        (t.card:ℝ) ≤ (primeCountBelow G (2^(n+1)):ℝ)).trans (count _ (by
          have hp : 0 < (2:ℕ)^(n+1) := by positivity
          omega))
    have hw (p : Nat.Primes) (hp : p∈t) :
        MassWeight G p ≤ (2/ε)*((2:ℝ)^n)^(-1+ε/2) := by
      have hpos : 0 < (p:ℕ) := p.property.pos
      have hp0 : 0 < ((p:ℕ):ℝ) := by exact_mod_cast hpos
      have hpge : (2:ℝ)^n ≤ ((p:ℕ):ℝ) := by exact_mod_cast (ht p hp).2.1
      unfold MassWeight
      rw [if_pos (ht p hp).1]
      calc
        _ ≤ (((p:ℕ):ℝ)^(ε/2)/(ε/2))/((p:ℕ):ℝ) :=
          div_le_div_of_nonneg_right (Real.log_le_rpow_div hp0.le (by linarith)) hp0.le
        _ = (2/ε)*((p:ℕ):ℝ)^(-1+ε/2) := by
          rw [show (-1+ε/2:ℝ)=ε/2-1 by ring, Real.rpow_sub hp0, Real.rpow_one]
          field_simp [hε.ne',hp0.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hnpos hpge (by linarith)) (by positivity)
    calc
      _ ≤ ∑ _p ∈ t, (2/ε)*((2:ℝ)^n)^(-1+ε/2) := Finset.sum_le_sum hw
      _ = (t.card:ℝ)*((2/ε)*((2:ℝ)^n)^(-1+ε/2)) := by simp
      _ ≤ (C*((2^(n+1):ℕ):ℝ)^(1-ε))*((2/ε)*((2:ℝ)^n)^(-1+ε/2)) :=
        mul_le_mul_of_nonneg_right hcards (by positivity)
      _ = A*r^n := by
        push_cast
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0:ℝ)≤2)]
        have hprod : ((2:ℝ)^n)^(1-ε)*((2:ℝ)^n)^(-1+ε/2) = r^n := by
          rw [← Real.rpow_add hnpos, show (1-ε)+(-1+ε/2) = -ε/2 by ring]
          calc
            ((2:ℝ)^n)^(-ε/2) = (2:ℝ)^((n:ℝ)*(-ε/2)) :=
              (Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2) n (-ε/2)).symm
            _ = r^n := by
              dsimp [r]
              rw [mul_comm (n:ℝ) (-ε/2), Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
        dsimp [A]; rw [← hprod]; ring
  apply hG
  apply summable_of_sum_le (massWeight_nonneg G) (c := ∑' n : ℕ, A*r^n)
  intro t
  let tG : Finset Nat.Primes := t.filter (fun p : Nat.Primes => p ∈ G)
  have hfilter : ∑ p ∈ t, MassWeight G p = ∑ p ∈ tG, MassWeight G p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hn : p∉G := fun hh => hnot (Finset.mem_filter.mpr ⟨hp,hh⟩)
    simp [MassWeight,hn]
  let F (n : ℕ) : Finset Nat.Primes := tG.filter (fun p : Nat.Primes => p.val < (2:ℕ)^n)
  have hpart : ∀ n : ℕ, ∑ p ∈ F n, MassWeight G p ≤ ∑ i ∈ range n, A*r^i := by
    intro n
    induction n with
    | zero =>
      have hz : F 0 = ∅ := by
        ext p
        have hp : 2 ≤ (p:ℕ) := p.property.two_le
        simp [F, show ¬ (p:ℕ)<1 by omega]
      simp [hz]
    | succ n ih =>
      let S : Finset Nat.Primes := tG.filter (fun p : Nat.Primes => (2:ℕ)^n ≤ p.val ∧ p.val < 2^(n+1))
      have hd : Disjoint (F n) S := by
        rw [Finset.disjoint_left]
        intro p hp hs
        exact (not_le_of_gt (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hs).2.1
      have heq : F (n+1) = F n ∪ S := by
        ext p
        simp only [F,S,Finset.mem_filter,Finset.mem_union]
        have hpow : (2:ℕ)^n ≤ 2^(n+1) := by rw [pow_succ]; omega
        constructor
        · rintro ⟨hp, hnext⟩
          by_cases hsmall : p.val < (2:ℕ)^n
          · exact Or.inl ⟨hp, hsmall⟩
          · exact Or.inr ⟨hp, Nat.le_of_not_gt hsmall, hnext⟩
        · rintro (⟨hp, hsmall⟩ | ⟨hp, _, hnext⟩)
          · exact ⟨hp, hsmall.trans_le hpow⟩
          · exact ⟨hp, hnext⟩
      have hs := shell S n (by
        intro p hp
        have hh : p ∈ tG ∧ (2:ℕ)^n ≤ p.val ∧ p.val < 2^(n+1) :=
          Finset.mem_filter.mp hp
        exact ⟨(Finset.mem_filter.mp hh.1).2,hh.2.1,hh.2.2⟩)
      rw [heq,Finset.sum_union hd,Finset.sum_range_succ]
      exact add_le_add ih hs
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ p∈tG, (p:ℕ)<2^N := by
    let M : ℕ := tG.sup (fun p : Nat.Primes => p.val)
    refine ⟨M+1,fun p hp => ?_⟩
    have hh : (p:ℕ)≤M := Finset.le_sup hp
    have hpow : M<2^(M+1) := by
      induction M with
      | zero => norm_num
      | succ m ih => rw [pow_succ]; omega
    exact hh.trans_lt hpow
  have hFN : F N = tG := by
    ext p; simp only [F,Finset.mem_filter]; exact ⟨And.left,fun hp => ⟨hp,hN p hp⟩⟩
  rw [hfilter,← hFN]
  exact (hpart N).trans (hsum.sum_le_tsum _ (fun n _ => mul_nonneg hA (pow_nonneg hr0 n)))

end Zeta23.Step4Compression.Weighted.S1
