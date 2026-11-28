import Zeta23.Statement.SeamClosed
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Identify stock Mathlib nontrivial zeta zeros with the actual strip-zero carrier. -/

noncomputable section

namespace Zeta23.ExceptionalZero

open Complex

/-- A zeta zero cannot have real part at least one. -/
theorem re_lt_one_of_riemannZeta_zero
    {s : ℂ}
    (hz : riemannZeta s = 0) :
    s.re < 1 := by
  by_contra h
  have hge : 1 ≤ s.re := le_of_not_gt h
  exact (riemannZeta_ne_zero_of_one_le_re hge) hz

/-- Away from non-positive integers, a zeta zero cannot have non-positive real
part: reflect it through the functional equation to a zero with real part at
least one, contradicting Mathlib nonvanishing. -/
theorem re_pos_of_riemannZeta_zero_of_not_neg_nat
    {s : ℂ}
    (hz : riemannZeta s = 0)
    (hneg : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    0 < s.re := by
  by_contra h
  have hle : s.re ≤ 0 := le_of_not_gt h
  have hs1 : s ≠ 1 := by
    intro hs
    subst s
    norm_num at hle
  have hreflect :
      riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_one_sub hneg hs1, hz]
    simp
  have hre : 1 ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact (riemannZeta_ne_zero_of_one_le_re hre) hreflect

/-- Zeta is nonzero at every negative odd integer.

This route deliberately avoids the special-value theorem
`riemannZeta_two_mul_nat`: on the pinned Mathlib revision that theorem carries
`sorryAx` through its Fourier-series ancestry.  Instead, a hypothetical zero
at a negative odd integer would force the completed zeta function to vanish
there because `Gammaℝ` is nonzero exactly away from negative even integers.
The completed functional equation then transports that zero to real part at
least one, contradicting `riemannZeta_ne_zero_of_one_le_re`. -/
theorem riemannZeta_neg_odd_ne_zero
    (k : ℕ) :
    riemannZeta (-((2 * k + 1 : ℕ) : ℂ)) ≠ 0 := by
  intro hz
  let s : ℂ := -((2 * k + 1 : ℕ) : ℂ)
  have hs0 : s ≠ 0 := by
    dsimp [s]
    apply neg_ne_zero.mpr
    exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hzero
    rw [Gammaℝ_eq_zero_iff] at hzero
    obtain ⟨n, hn⟩ := hzero
    dsimp [s] at hn
    have hnat : 2 * k + 1 = 2 * n := by
      exact_mod_cast (neg_inj.mp hn)
    omega
  have hz_s : riemannZeta s = 0 := by
    simpa [s] using hz
  have hcomp_s : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz_s
    rcases (div_eq_zero_iff.mp hz_s) with h | h
    · exact h
    · exact (hGamma h).elim
  let t : ℂ := 1 - s
  have htRe : 1 ≤ t.re := by
    dsimp [t, s]
    norm_num
    have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith
  have ht0 : t ≠ 0 := by
    intro ht
    have h := htRe
    rw [ht] at h
    norm_num at h
  have hcomp_t : completedRiemannZeta t = 0 := by
    change completedRiemannZeta (1 - s) = 0
    rw [completedRiemannZeta_one_sub]
    exact hcomp_s
  have hz_t : riemannZeta t = 0 := by
    rw [riemannZeta_def_of_ne_zero ht0, hcomp_t]
    simp
  exact (riemannZeta_ne_zero_of_one_le_re htRe) hz_t

/-- The only non-positive integer zeros of zeta are the standard negative even
trivial zeros. -/
theorem negativeIntegerZeroClassification
    (n : ℕ)
    (hz : riemannZeta (-(n : ℂ)) = 0) :
    ∃ m : ℕ, (-(n : ℂ)) = -2 * (m + 1) := by
  rcases Nat.even_or_odd' n with ⟨k, (rfl | rfl)⟩
  · by_cases hk : k = 0
    · subst k
      norm_num [riemannZeta_zero] at hz
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      refine ⟨m, ?_⟩
      push_cast
      ring
  · exact (riemannZeta_neg_odd_ne_zero k hz).elim

/-- Mathlib's "nontrivial zero" hypotheses imply the repository's open-strip
`IsNontrivialZero`.  This discharges the terminal statement seam without any
RH-specific finite input. -/
theorem isNontrivialZero_of_mathlib_nontrivialZero
    {s : ℂ}
    (hz : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1))
    (_hs1 : s ≠ 1) :
    IsNontrivialZero s := by
  refine ⟨hz, ?_, re_lt_one_of_riemannZeta_zero hz⟩
  by_cases hnegNat : ∃ n : ℕ, s = -(n : ℂ)
  · obtain ⟨n, hn⟩ := hnegNat
    subst s
    exfalso
    exact htriv (negativeIntegerZeroClassification n hz)
  · exact re_pos_of_riemannZeta_zero_of_not_neg_nat hz
      (fun n hn => hnegNat ⟨n, hn⟩)

end Zeta23.ExceptionalZero

#print axioms Zeta23.ExceptionalZero.re_lt_one_of_riemannZeta_zero
#print axioms Zeta23.ExceptionalZero.re_pos_of_riemannZeta_zero_of_not_neg_nat
#print axioms Zeta23.ExceptionalZero.riemannZeta_neg_odd_ne_zero
#print axioms Zeta23.ExceptionalZero.negativeIntegerZeroClassification
#print axioms Zeta23.ExceptionalZero.isNontrivialZero_of_mathlib_nontrivialZero
