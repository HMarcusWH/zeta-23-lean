import Zeta23.Step4Compression.Weighted.S1.BadDensity

/-!
# S1 supplier reductions

These are implications between the existing S1 supplier propositions. No
arithmetic supplier, Riemann hypothesis, or attributed eventual upper bound is
used to prove them. In particular, the null-sequence and all-exponent targets
are equivalent by monotonicity of the actual cofinal energy predicate.

The prime, its positive constant, and each complete-window witness are retained
when increasing the exponent. The selected-prime conclusions remain conditional
on the stated population premise.
-/

noncomputable section
open Filter Set
open scoped Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common

namespace Zeta23.Step4Compression.Weighted.S1

/-- Enlarging a population preserves the exact cofinal counting lower bounds. -/
theorem countRich_mono_of_subset {G H : Set Nat.Primes}
    (hsub : G ⊆ H) (hG : CountRich G) : CountRich H := by
  intro ε hε hε1 B
  obtain ⟨X, hX, hcount⟩ := hG ε hε hε1 B
  refine ⟨X, hX, hcount.trans ?_⟩
  exact_mod_cast primeCountBelow_mono hsub X

/-- Increasing the exponent keeps the same prime, constant and cofinal
complete-window witnesses. No threshold uniform in the prime is needed. -/
theorem Good.mono {κ κ' : ℝ} {d : Nat.Primes}
    (hgood : Good κ d) (hκ : κ ≤ κ') : Good κ' d := by
  obtain ⟨hd, C, hC, hu⟩ := hgood
  refine ⟨hd, C, hC, fun B => ?_⟩
  obtain ⟨Y, hY, hupper⟩ := hu B
  have hY1 : 1 ≤ Y := by
    linarith [(le_max_right B (2 : ℝ)).trans hY]
  exact ⟨Y, hY, hupper.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 hκ) hC.le)⟩

/-- The same exponent monotonicity holds for the actual generalized energy. -/
theorem GeneralGood.mono {p L κ κ' : ℝ} {d : Nat.Primes}
    (hgood : GeneralGood p L κ d) (hκ : κ ≤ κ') : GeneralGood p L κ' d := by
  obtain ⟨hd, C, hC, hu⟩ := hgood
  refine ⟨hd, C, hC, fun B => ?_⟩
  obtain ⟨Y, hY, hupper⟩ := hu B
  have hY1 : 1 ≤ Y := by
    linarith [(le_max_right B (2 : ℝ)).trans hY]
  exact ⟨Y, hY, hupper.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 hκ) hC.le)⟩

theorem countRich_good_mono {κ κ' : ℝ} (hκ : κ ≤ κ')
    (hG : CountRich {d | Good κ d}) : CountRich {d | Good κ' d} := by
  exact countRich_mono_of_subset (fun _ hd => Good.mono hd hκ) hG

/-- A fixed positive null sequence supplies every positive exponent, without
passing through a terminal theorem or requiring one prime for all exponents. -/
theorem countRich_good_supplier_of_null_sequence
    (hs : countRich_good_supplier_null_sequence_target) :
    countRich_good_supplier_target := by
  obtain ⟨κ, _, hlim, hrich⟩ := hs
  intro η hη
  obtain ⟨i, hi⟩ := (hlim.eventually (Iio_mem_nhds hη)).exists
  change κ i < η at hi
  exact countRich_good_mono hi.le (hrich i)

/-- The explicit sequence is `κ i = 1 / (i + 1)`. This proof does not import
the M26 arithmetic construction. -/
theorem countRich_good_supplier_null_sequence_of_all_exponents
    (hs : countRich_good_supplier_target) :
    countRich_good_supplier_null_sequence_target := by
  let κ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hpos : ∀ i, 0 < κ i := by
    intro i
    dsimp [κ]
    positivity
  exact ⟨κ, hpos, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun i => hs (κ i) (hpos i)⟩

/-- This equivalence reconciles the two frozen S1.09 alternatives. It is not a
proof of either supplier proposition. -/
theorem countRich_good_supplier_iff_null_sequence :
    countRich_good_supplier_target ↔ countRich_good_supplier_null_sequence_target :=
  ⟨countRich_good_supplier_null_sequence_of_all_exponents,
    countRich_good_supplier_of_null_sequence⟩

/-- At any one exponent with a rich good population, select one prime that
also avoids the requested finite-height twist rectangle. Its `Good` witness
retains the constant before the later observation horizon. -/
theorem exists_good_prime_twistsAvoid (κ b T : ℝ)
    (hG : CountRich {d | Good κ d}) (hb : 1 / 2 < b) (hT : 0 ≤ T) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d := by
  obtain ⟨d, hd, hAvoid⟩ := countRich_twist_selection {d | Good κ d} b T
    (fun _ hd => hd.1) hG hb hT
  exact ⟨d, hd.1, hAvoid, hd⟩

theorem selected_prime_cofinal_supplier_of_countRich_good_supplier
    (hs : countRich_good_supplier_target) :
    selected_prime_cofinal_supplier_target := by
  intro κ b T hκ hb hT
  exact exists_good_prime_twistsAvoid κ b T (hs κ hκ) hb hT

theorem selected_prime_cofinal_supplier_of_countRich_null_sequence
    (hs : countRich_good_supplier_null_sequence_target) :
    selected_prime_cofinal_supplier_target :=
  selected_prime_cofinal_supplier_of_countRich_good_supplier
    (countRich_good_supplier_of_null_sequence hs)

/-- Restricted population estimates give selected primes on precisely that
range. In particular a lower endpoint such as `9/8` is retained explicitly. -/
theorem selected_prime_cofinal_above_of_countRich_good_above (κ₀ : ℝ)
    (hs : ∀ κ : ℝ, κ₀ ≤ κ → CountRich {d | Good κ d}) :
    ∀ κ b T : ℝ, κ₀ ≤ κ → 1 / 2 < b → 0 ≤ T →
      ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d := by
  intro κ b T hκ hb hT
  exact exists_good_prime_twistsAvoid κ b T (hs κ hκ) hb hT

end Zeta23.Step4Compression.Weighted.S1
