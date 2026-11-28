import Zeta23Arithmetic.New.Endgame.PrimeError
import Zeta23.OPICATerminal.Analytic.PositiveEnergyWindow

/-! The weighted principal prime source and its signed meromorphic residues. -/
noncomputable section
open Set
open DirichletCharacter
open scoped BigOperators

namespace Zeta23.OPICATerminal.Weighted

/-- The single auxiliary prime class used in the compact arithmetic theorem. -/
def AllowedPrime (d : Nat.Primes) : Prop :=
  (d : ZMod 18480) = (9239 : ZMod 18480)

def weightedRamp (d : Nat.Primes) (x : ℝ) : ℝ :=
  x * primeError (d : ℕ) 18480 x

def weightedEnergy (d : Nat.Primes) (Y : ℝ) : ℝ :=
  positiveWindowEnergy (weightedRamp d) Y

/-- Cast analytic orders into the complex numbers before subtracting. -/
def weightedResidue (d : Nat.Primes) (s : ℂ) : ℂ :=
  (∑ ξ : DirichletCharacter ℂ 18480,
    ((analyticOrderNatAt (@entireL 18480 _ ξ) s : ℂ) -
      (analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) s : ℂ))) /
        (Nat.totient 18480 : ℂ) / (s * (1 - s))

theorem allowed_prime_facts {d : Nat.Primes} (hd : AllowedPrime d) :
    d.1 % 8 = 7 ∧ (18480 : ℕ).Coprime (d : ℕ) := by
  have hmod : (d : ℕ) % 18480 = 9239 := by
    have h := (ZMod.natCast_eq_natCast_iff (d : ℕ) 9239 18480).1 hd
    simpa [Nat.ModEq] using h
  constructor
  · rw [← Nat.mod_mod_of_dvd (d : ℕ) (by decide : 8 ∣ 18480), hmod]
  · change Nat.gcd 18480 (d : ℕ) = 1
    rw [Nat.gcd_rec, hmod]
    decide

/-- On a positive interval, pad the prime sum to a single finite cutoff. -/
theorem weightedRamp_continuousOn (d : Nat.Primes) {u v : ℝ}
    (hu : 0 < u) : ContinuousOn (weightedRamp d) (Icc u v) := by
  obtain ⟨A, hA⟩ := exists_nat_ge v
  let summand (n : ℕ) (x : ℝ) :=
    lambdaClass (d : ℕ) 18480 n * max ((A : ℝ) / n - (A : ℝ) / x) 0 / A
  let padded (x : ℝ) := (∑ n ∈ Finset.Icc 1 A, summand n x) -
    Real.log x / Nat.totient 18480 - (logDerivMean (d : ℕ) 18480 1).re
  have hdiv : ContinuousOn (fun x : ℝ => (A : ℝ) / x) (Icc u v) :=
    continuousOn_const.div continuous_id.continuousOn
      (fun x hx => (hu.trans_le hx.1).ne')
  have hsum : ContinuousOn (fun x => ∑ n ∈ Finset.Icc 1 A, summand n x) (Icc u v) := by
    apply continuousOn_finsetSum
    intro n _
    exact (continuousOn_const.mul
      ((continuousOn_const.sub hdiv).sup continuousOn_const)).div_const _
  have hlog : ContinuousOn Real.log (Icc u v) :=
    Real.continuousOn_log.mono (fun x hx => (hu.trans_le hx.1).ne')
  have hpad : ContinuousOn padded (Icc u v) :=
    (hsum.sub (hlog.div_const _)).sub continuousOn_const
  refine (continuous_id.continuousOn.mul hpad).congr ?_
  intro x hx
  change x * primeError (d : ℕ) 18480 x = x * padded x
  rw [primeError_eq_sum (d := (d : ℕ)) (M := 18480) A
    (hu.trans_le hx.1) (hx.2.trans hA)]
  rfl

theorem weightedEnergy_nonneg (d : Nat.Primes) {Y : ℝ} (hY : 2 ≤ Y) :
    0 ≤ weightedEnergy d Y :=
  positive_window_energy_nonneg hY

theorem isPolar_weighted_primeError (d : Nat.Primes) (hd : AllowedPrime d) :
    IsPolar (fun u => primeError (d : ℕ) 18480 (Real.exp u)) (weightedResidue d) := by
  obtain ⟨hmod, hcoprime⟩ := allowed_prime_facts hd
  exact isPolar_primeError hmod hcoprime

end Zeta23.OPICATerminal.Weighted

