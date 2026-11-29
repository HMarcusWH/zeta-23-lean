import Zeta23.OPICATerminal.Analytic.Weighted.PolarToPoleData
import Zeta23.OPICATerminal.Analytic.Weighted.PrimeErrorSource
import Zeta23.Statement.SeamClosed
import Zeta23Arithmetic.Lib.Analytic.QuadraticTwist.ZeroFreeTwist

/-! Exact signed residues of the weighted source, using one auxiliary prime
with simultaneous finite-height avoidance for all of its twists. -/

open Complex DirichletCharacter
open scoped BigOperators

noncomputable section

namespace Zeta23.OPICATerminal.Weighted

/-- The avoided zeros belong to the auxiliary quadratic twists only. -/
def TwistsAvoid (d : Nat.Primes) (b T : ℝ) : Prop :=
  ∀ (ξ : DirichletCharacter ℂ 18480) (s : ℂ),
    b ≤ s.re → |s.im| ≤ T → entireL (quadTwist ξ (d : ℕ)) s ≠ 0

theorem exists_allowed_twistsAvoid {b T : ℝ} (hb : 1 / 2 < b) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T := by
  have ha : IsUnit (9239 : ZMod 18480) := by
    apply (ZMod.isUnit_iff_coprime 9239 18480).2
    change Nat.gcd 9239 18480 = 1
    rfl
  exact exists_entireL_quadTwist_ne_zero T hb ha (fun _ hd => allowed_prime_facts hd)

theorem weightedResidue_eq_zero_of_one_le_re (d : Nat.Primes) {s : ℂ}
    (hs : 1 ≤ s.re) : weightedResidue d s = 0 := by
  have hUntwisted (ξ : DirichletCharacter ℂ 18480) :
      analyticOrderNatAt (entireL ξ) s = 0 :=
    (tendsto_sub_mul_logDeriv_entireL ξ).1.mpr (entireL_ne_zero ξ hs)
  have hTwisted (ξ : DirichletCharacter ℂ 18480) :
      analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) s = 0 :=
    (tendsto_sub_mul_logDeriv_entireL (quadTwist ξ (d : ℕ))).1.mpr (entireL_ne_zero _ hs)
  simp [weightedResidue, hUntwisted, hTwisted]

private theorem weightedResidue_of_twistsAvoid {d : Nat.Primes} {b T : ℝ} {s : ℂ}
    (hs : b ≤ s.re) (hi : |s.im| ≤ T) (hAvoid : TwistsAvoid d b T) :
    weightedResidue d s =
      ((∑ ξ : DirichletCharacter ℂ 18480, analyticOrderNatAt (entireL ξ) s : ℕ) : ℂ) /
        (Nat.totient 18480 : ℂ) / (s * (1 - s)) := by
  have hTwisted (ξ : DirichletCharacter ℂ 18480) :
      analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) s = 0 :=
    (tendsto_sub_mul_logDeriv_entireL (quadTwist ξ (d : ℕ))).1.mpr (hAvoid ξ s hs hi)
  simp only [weightedResidue, hTwisted, Nat.cast_zero, sub_zero, Nat.cast_sum]

theorem weightedResidue_positive_real {d : Nat.Primes} {b T : ℝ}
    (hb : 1 / 2 < b) (hT : 0 ≤ T) (hAvoid : TwistsAvoid d b T) :
    ∀ x : ℝ, b < x → weightedResidue d (x : ℂ) ≠ 0 →
      0 < (weightedResidue d (x : ℂ)).re ∧ (weightedResidue d (x : ℂ)).im = 0 := by
  intro x hx hResidue
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 := by
    by_contra! h
    exact hResidue (weightedResidue_eq_zero_of_one_le_re d (s := (x : ℂ)) (by simpa using h))
  let n : ℕ := ∑ ξ : DirichletCharacter ℂ 18480, analyticOrderNatAt (entireL ξ) (x : ℂ)
  have htot : 0 < Nat.totient 18480 := Nat.totient_pos.mpr (by norm_num)
  have hEval : weightedResidue d (x : ℂ) =
      (((n : ℝ) / (Nat.totient 18480 : ℝ) / (x * (1 - x)) : ℝ) : ℂ) := by
    rw [weightedResidue_of_twistsAvoid (s := (x : ℂ)) (by simpa using hx.le)
      (by simpa using hT) hAvoid]
    push_cast <;> simp only [n, Nat.cast_sum]
  have hn : n ≠ 0 := by
    intro h
    exact hResidue (by rw [hEval, h]; simp)
  rw [hEval, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast htot))
    (mul_pos hx0 (sub_pos.mpr hx1)), rfl⟩

theorem weightedResidue_ne_zero_at_actual_zero {d : Nat.Primes} {b T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ zetaZeroConfig.carrier) (hr : b ≤ ρ.re)
    (hi : |ρ.im| ≤ T) (hAvoid : TwistsAvoid d b T) :
    weightedResidue d ρ ≠ 0 := by
  classical
  have hz : IsNontrivialZero ρ := by simpa using hρ
  have hρ0 : ρ ≠ 0 := by rintro rfl; simpa using hz.2.1
  have hρ1 : ρ ≠ 1 := hz.not_trivial.2
  have hPrincipal : entireL (1 : DirichletCharacter ℂ 18480) ρ = 0 := by
    have hTriv : DirichletCharacter.LFunctionTrivChar 18480 ρ = 0 := by
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hρ1, hz.1, mul_zero]
    simp only [entireL, eq_self, if_true, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hρ1, hTriv, mul_zero]
  have hOrder : 0 < analyticOrderNatAt (entireL (1 : DirichletCharacter ℂ 18480)) ρ := by
    apply Nat.pos_of_ne_zero
    intro he
    exact ((tendsto_sub_mul_logDeriv_entireL (1 : DirichletCharacter ℂ 18480)).1.mp he) hPrincipal
  have hSum : 0 < ∑ ξ : DirichletCharacter ℂ 18480, analyticOrderNatAt (entireL ξ) ρ := by
    refine hOrder.trans_le ?_
    exact Finset.single_le_sum
      (f := fun ξ : DirichletCharacter ℂ 18480 => analyticOrderNatAt (entireL ξ) ρ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (1 : DirichletCharacter ℂ 18480))
  have hn : ((∑ ξ : DirichletCharacter ℂ 18480, analyticOrderNatAt (entireL ξ) ρ : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast hSum.ne'
  have htot : (Nat.totient 18480 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by norm_num : 0 < 18480)).ne'
  rw [weightedResidue_of_twistsAvoid hr hi hAvoid]
  exact div_ne_zero (div_ne_zero hn htot) (mul_ne_zero hρ0 (sub_ne_zero.mpr (Ne.symm hρ1)))

theorem weighted_shifted_poleData (d : Nat.Primes) (hd : AllowedPrime d) {b T : ℝ}
    (hb : 1 / 2 < b) (hT : 0 ≤ T) (hAvoid : TwistsAvoid d b T) :
    ∃ F : ℂ → ℂ, Deduction.PoleData
      (fun u => Real.exp (-b * u) * weightedRamp d (Real.exp u)) F
      (shiftedPoleSet (weightedResidue d) b) := by
  have hExp (u : ℝ) : Real.exp (-b * u) * weightedRamp d (Real.exp u) =
      Real.exp ((1 - b) * u) * primeError (d : ℕ) 18480 (Real.exp u) := by
    have hExponent : -b * u + u = (1 - b) * u := by ring
    rw [weightedRamp, ← mul_assoc, ← Real.exp_add, hExponent]
  simp_rw [hExp]
  exact shifted_poleData_of_isPolar (isPolar_weighted_primeError d hd) (by linarith)
    (weightedResidue_positive_real hb hT hAvoid)

end Zeta23.OPICATerminal.Weighted
