import Init

/-! Small exact controls for the order-one served-prime example. The certificates
are kernel-reduced natural number equalities. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedFixture

private def checkDivisors (n start : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => n % (start + count) != 0 && checkDivisors n start count

private theorem checked_remainders {n start count : Nat} (h : checkDivisors n start count = true)
    {i : Nat} (hi : i < count) : n % (start + i) ≠ 0 := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [checkDivisors, Bool.and_eq_true, bne_iff_ne] at h
    by_cases hlast : i = count
    · simpa [hlast] using h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trial_division_certificates :
    (∀ k : Nat, 2 ≤ k → k ≤ 96 → 9239 % k ≠ 0) ∧
    (∀ k : Nat, 2 ≤ k → k ≤ 732 → 535919 % k ≠ 0) := by
  have hd : checkDivisors 9239 2 95 = true := rfl
  have hp : checkDivisors 535919 2 731 = true := rfl
  constructor
  · intro k hlo hhi
    have this := checked_remainders hd (i := k-2) (by omega)
    simpa [show 2 + (k-2) = k by omega] using this
  · intro k hlo hhi
    have this := checked_remainders hp (i := k-2) (by omega)
    simpa [show 2 + (k-2) = k by omega] using this

set_option exponentiation.threshold 5000 in
theorem residue_certificates :
    96^2 ≤ (9239 : Nat) ∧ 9239 < 97^2 ∧
    732^2 ≤ (535919 : Nat) ∧ 535919 < 733^2 ∧
    535919 + 1 = 29 * 18480 ∧ 535919 % 9239 = 57 ∧
    57^4619 % 9239 = 9238 := by
  exact ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedFixture
