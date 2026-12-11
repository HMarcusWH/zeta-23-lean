import Zeta23.OPICARound6.PrimeFactorPaths.NativeCells

/- Literal supplemental comparisons reconstructed after the research originals.
   The four local definitions reproduce the finite law and native prime set.
   These targets confer no admission. -/

open scoped BigOperators

namespace ConditionedExpected

def label (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

noncomputable def baseMass (P : Finset ℕ) : ℝ := ∏ p ∈ P, (p : ℝ) / (p + 1)

noncomputable def atom (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (p + 1 : ℝ)⁻¹) * ∏ p ∈ P \ S, (p : ℝ) / (p + 1)

def atom_mul_label : Prop :=
  ∀ {P S : Finset ℕ} (h : S ⊆ P),
    atom P S * (label S : ℝ) = baseMass P

def atom_eq_baseMass_div_label : Prop :=
  ∀ {P S : Finset ℕ} (h : S ⊆ P)
    (hprime : ∀ p ∈ S, Nat.Prime p),
    atom P S = baseMass P / (label S : ℝ)

def family_reweight : Prop :=
  ∀ (P : Finset ℕ) (family : Finset (Finset ℕ))
    (hf : ∀ S ∈ family, S ⊆ P) (test : Finset ℕ → ℝ),
    (∑ S ∈ family, atom P S * (label S : ℝ) * test S) = baseMass P * ∑ S ∈ family, test S

def primes_recovered : Prop :=
  ∀ {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p),
    (label S).primeFactors = S

def squarefree_rows_reweight : Prop :=
  ∀ (P rows : Finset ℕ)
    (hsq : ∀ n ∈ rows, Squarefree n) (hsupp : ∀ n ∈ rows, n.primeFactors ⊆ P)
    (test : ℕ → ℝ),
    (∑ S ∈ rows.image Nat.primeFactors, atom P S * (label S : ℝ) * test (label S)) =
      baseMass P * ∑ n ∈ rows, test n

open Zeta23.OPICARound6.PrimeFactorPaths
open Zeta23.OPICARound6.PrimeFactorPaths.NativeCells

def nativePrimes (X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter fun p => p.Prime ∧ roughCutoff X < p

def native_rows : Prop :=
  ∀ (X : ℕ) (j : Key) (rows : Finset ℕ) (hr : rows ⊆ rawLabels X j)
    (test : ℕ → ℝ),
    (∑ S ∈ rows.image Nat.primeFactors, atom (nativePrimes X) S * (label S : ℝ) * test (label S)) =
      baseMass (nativePrimes X) * ∑ n ∈ rows, test n

def native_survivor_charge : Prop :=
  ∀ (X : ℕ) (j : Key) (r : Removal),
    (∑ S ∈ (survivingLabels X j r).image Nat.primeFactors,
      atom (nativePrimes X) S * (label S : ℝ) * RoughNodeCharges.roughSign (roughCutoff X) (label S)) =
      baseMass (nativePrimes X) * survivorCharge X j r

end ConditionedExpected
