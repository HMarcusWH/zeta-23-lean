import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree

/-! Möbius inversion of the squarefree mask at a positive integer. -/
namespace Step4.RoughSquarefree

private theorem sq_dvd_iff_dvd_root {a b d : ℕ} (ha : Squarefree a) (hb : b ≠ 0) :
    d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  have hab : b ^ 2 * a ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) ha.ne_zero
  constructor
  · intro h
    have hd : d ≠ 0 := by
      rintro rfl
      exact hab (by simpa only [zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] using h)
    apply (Nat.factorization_le_iff_dvd hd hb).mp
    have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hab).mpr h
    intro p
    have hp := hfac p
    simp only [Nat.factorization_mul (pow_ne_zero 2 hb) ha.ne_zero, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
    have hpa := ha.natFactorization_le_one p
    omega
  · intro hd
    exact dvd_trans (pow_dvd_pow_of_dvd hd 2) (dvd_mul_right _ _)

theorem square_divisor_moebius_mask {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors with d ^ 2 ∣ n, ArithmeticFunction.moebius d) =
      if Squarefree n then (1 : ℤ) else 0 := by
  obtain ⟨a, b, _, hb, rfl, ha⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  have hdiv : (b ^ 2 * a).divisors.filter (fun d => d ^ 2 ∣ b ^ 2 * a) = b.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨(sq_dvd_iff_dvd_root ha hb.ne').mp hd, hb.ne'⟩
    · rintro ⟨hd, _⟩
      have h2 := (sq_dvd_iff_dvd_root ha hb.ne').mpr hd
      exact ⟨⟨dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) h2, hn⟩, h2⟩
  rw [hdiv, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  by_cases h : b = 1
  · subst b
    simp [ha]
  · have hns : ¬ Squarefree (b ^ 2 * a) := by
      intro hs
      have hu := hs b (by simp [← pow_two])
      exact h (Nat.isUnit_iff.mp hu)
    simp [h, hns]

/-- With a squarefree short divisor fixed, these two exact Möbius masks
select precisely the complementary factors whose product remains squarefree. -/
theorem squarefree_product_moebius_mask {a m : ℕ} (ha : Squarefree a) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors with d ^ 2 ∣ m, ArithmeticFunction.moebius d) *
      (∑ c ∈ (a.gcd m).divisors, ArithmeticFunction.moebius c) =
      if Squarefree (a * m) then (1 : ℤ) else 0 := by
  rw [square_divisor_moebius_mask hm, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases hc : a.Coprime m <;> by_cases hs : Squarefree m <;>
    simp [Nat.squarefree_mul_iff, ha, hs, hc]

end Step4.RoughSquarefree

#print axioms Step4.RoughSquarefree.square_divisor_moebius_mask
#print axioms Step4.RoughSquarefree.squarefree_product_moebius_mask
