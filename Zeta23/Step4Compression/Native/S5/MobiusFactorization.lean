import Zeta23.Step4Compression.Native.S5.LocalHistory

noncomputable section
open Real Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace Zeta23.Step4Compression.Native.S5

/-- Finite divisor triangle: no rearrangement of an infinite series. -/
theorem finite_divisor_triangle (N : ℕ) (F : ℕ→ℕ→ℝ) :
    (∑ n ∈ Icc 1 N,∑ p ∈ n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ m ∈ Icc 1 N,∑ k ∈ Icc 1 (N/m),F m k := by
  classical
  let S := Icc 1 N
  have hS : Ioc 0 N=S := by
    ext x; simp [S]; omega
  calc
    _ = ∑ n ∈ S,∑ p ∈ S ×ˢ S,if p.1*p.2=n then F p.1 p.2 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by omega) hn'.2,hS,Finset.sum_filter]
    _ = ∑ p ∈ S ×ˢ S,∑ n ∈ S,if p.1*p.2=n then F p.1 p.2 else 0 :=
      Finset.sum_comm
    _ = ∑ p ∈ S ×ˢ S,if p.1*p.2∈S then F p.1 p.2 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [Finset.sum_ite_eq']
    _ = ∑ m ∈ S,∑ k ∈ S,if m*k∈S then F m k else 0 := by
      rw [Finset.sum_product]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : 0 < m := by
        have := (Finset.mem_Icc.mp hm).1
        omega
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter,Finset.mem_Icc,S]
      constructor
      · rintro ⟨⟨hk1,hkN⟩,_,hprod⟩
        exact ⟨hk1,(Nat.le_div_iff_mul_le hm0).mpr (by simpa [Nat.mul_comm] using hprod)⟩
      · rintro ⟨hk1,hkdiv⟩
        have hprod : m*k≤N := by
          simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm0).mp hkdiv
        have hmk1 : 1 ≤ m * k := Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hm0.ne' (by omega))
        have hkN : k≤N := calc
          k = 1*k := by simp
          _ ≤ m*k := Nat.mul_le_mul_right _ (by omega)
          _ ≤ N := hprod
        exact ⟨⟨hk1,hkN⟩,hmk1,hprod⟩

/-- All positive integer factors and the exact local endpoint are retained. -/
theorem local_mobius_factorization (j : ℕ) (X t : ℝ) :
    localRamp j X t =
      ∑ m ∈ Icc 1 (Nat.floor (exp t)),
        ∑ k ∈ Icc 1 (Nat.floor (exp t)/m),
          if firstScale X < ((m*k:ℕ):ℝ) then
            (ArithmeticFunction.moebius m:ℝ)*log (k:ℝ) /
              sqrt ((m*k:ℕ):ℝ)*green j (t-log ((m*k:ℕ):ℝ))
          else 0 := by
  classical
  rw [← finite_divisor_triangle]
  unfold localRamp
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : firstScale X<(n:ℝ)
  · rw [if_pos h,vonMangoldt_eq_mobius_antidiagonal,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
    simp [he,h]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    simp [(Nat.mem_divisorsAntidiagonal.mp hp).1,h]

end Zeta23.Step4Compression.Native.S5
