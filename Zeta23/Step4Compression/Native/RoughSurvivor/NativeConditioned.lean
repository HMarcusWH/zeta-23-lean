import Zeta23.Step4Compression.Native.RoughSurvivor.ConditionedProduct
import Zeta23.OPICARound6.PrimeFactorPaths.NativeCells

open scoped BigOperators
open Zeta23.OPICARound6.PrimeFactorPaths
open Zeta23.OPICARound6.PrimeFactorPaths.NativeCells

namespace OPICA.Step4.ConditionedProduct

/-- The full prime universe above the actual roughness and through the original integer horizon. -/
def nativePrimes (X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter fun p => p.Prime ∧ roughCutoff X < p

/-- Any subset of an actual native cell has the exact integer product-weighted identity. -/
theorem native_rows (X : ℕ) (j : Key) (rows : Finset ℕ) (hr : rows ⊆ rawLabels X j)
    (test : ℕ → ℝ) :
    (∑ S ∈ rows.image Nat.primeFactors, atom (nativePrimes X) S * (label S : ℝ) * test (label S)) =
      baseMass (nativePrimes X) * ∑ n ∈ rows, test n := by
  apply squarefree_rows_reweight
  · intro n hn
    exact ((mem_terminalLabels X n).mp ((mem_rawLabels X j n).mp (hr hn)).1).2.2.1
  · intro n hn p hp
    have ht := (mem_terminalLabels X n).mp ((mem_rawLabels X j n).mp (hr hn)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primeFactors hp).trans ht.1)), Nat.prime_of_mem_primeFactors hp, ht.2.2.2 p hp⟩

/-- Both targets and spent partners are excluded exactly as in the registered survivor charge. -/
theorem native_survivor_charge (X : ℕ) (j : Key) (r : Removal) :
    (∑ S ∈ (survivingLabels X j r).image Nat.primeFactors,
      atom (nativePrimes X) S * (label S : ℝ) * RoughNodeCharges.roughSign (roughCutoff X) (label S)) =
      baseMass (nativePrimes X) * survivorCharge X j r :=
  native_rows X j (survivingLabels X j r) (fun _ hn => (Finset.mem_sdiff.mp hn).1)
    (RoughNodeCharges.roughSign (roughCutoff X))

end OPICA.Step4.ConditionedProduct
