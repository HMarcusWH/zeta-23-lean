import Zeta23Arithmetic.New.Endgame.PrimeError

/-! Character expansion of the actual finite-modulus prime weights on Re s > 1.
The orthogonality calculation is extracted from the proof of `isPolar_primeError`
in the Alpöge / Claude arithmetic source (Apache-2.0). The pole and the regular
part are exposed separately for the shifted-contour calculation. -/
noncomputable section
open ArithmeticFunction DirichletCharacter Complex Finset Nat Real vonMangoldt
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The coefficient identity holds at every integer before taking a series. -/
theorem lambdaClass_character_coefficient (d M : ℕ) [Fact d.Prime] [NeZero M] (n : ℕ) :
    (lambdaClass d M n : ℂ) = (φ M : ℂ)⁻¹ *
      ∑ ξ : DirichletCharacter ℂ M, (ξ n * (vonMangoldt n : ℂ) - quadTwist ξ d n * (vonMangoldt n : ℂ)) := by
  have twist (ξ : DirichletCharacter ℂ M) :
      quadTwist ξ d n = ξ n * (legendreSym d n : ℂ) := by
    exact_mod_cast quadTwist_apply ξ d (n : ℤ)
  change (((residueClass (1 : ZMod M) n) * (1 - (chiK d n : ℝ)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, chiK_eq_legendreSym]
  push_cast
  rw [residueClass_apply (isUnit_one : IsUnit (1 : ZMod M)) n]
  simp only [ZMod.inv_one, map_one, one_mul, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [twist]
  ring

/-- The absolutely convergent character series before collecting its pole. -/
theorem lambdaClass_character_series (d M : ℕ) [Fact d.Prime] [NeZero M] {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (lambdaClass d M n : ℂ)) s
      ((∑ ξ : DirichletCharacter ℂ M,
        (((if ξ = 1 then 1 else 0) / (s-1) - logDeriv (entireL ξ) s) -
         ((if quadTwist ξ d = 1 then 1 else 0) / (s-1) - logDeriv (entireL (quadTwist ξ d)) s))) /
        (φ M : ℂ)) := by
  have series := (LSeriesHasSum.sum (S := Finset.univ) fun ξ _ =>
    (@LSeriesHasSum_mul_vonMangoldt M ξ _ s hs).sub
      (LSeriesHasSum_mul_vonMangoldt (quadTwist ξ d) hs)).smul (φ M : ℂ)⁻¹
  rw [div_eq_inv_mul]
  refine (LSeriesHasSum_congr s _ ?_).mp series
  intro n _
  rw [lambdaClass_character_coefficient]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply]

/-- The principal character gives the pole and the finite part has exactly the
offset appearing in the repository's definition of `primeError`. -/
theorem lambdaClass_series_pole_and_regular (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hcop : M.Coprime d) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (lambdaClass d M n : ℂ)) s =
      (1 / (s-1)) / (φ M : ℂ) + logDerivMean d M s + 1 / (φ M : ℂ) := by
  have term (ξ : DirichletCharacter ℂ M) :
      (((if ξ = 1 then 1 else 0) / (s-1) - logDeriv (entireL ξ) s) -
       ((if quadTwist ξ d = 1 then 1 else 0) / (s-1) - logDeriv (entireL (quadTwist ξ d)) s)) =
      (if ξ = 1 then 1 / (s-1) else 0) +
        (logDeriv (entireL (quadTwist ξ d)) s - logDeriv (entireL ξ) s) := by
    rw [ite_eq_right (quadTwist_ne_one ξ d (by omega) hcop)]
    by_cases h : ξ = 1 <;> simp [h] <;> ring
  rw [(lambdaClass_character_series d M hs).LSeries_eq]
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, logDerivMean]
  ring

end Zeta23Arithmetic.Research.Step4Compression.Continuation
