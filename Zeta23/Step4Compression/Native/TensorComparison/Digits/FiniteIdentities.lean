import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!+# Finite identities for the actual digit bit polynomial

The bit polynomial below is the polynomial in ERH Lemma 19.3. We reconstruct
the k = 2 and k = 3 identities retained in the supplied Round 8 controls, over
an arbitrary commutative ring, and the first Dwork slope identity.

Source: `round8/erh/controls/generate_erh_controls.py` in the archived
`Encabulator-Round8-Analytic-Closure-2026-12-14.zip`, which records the source
ERH lemma and its finite polynomial certificates. The formulas and proof
bodies here are reconstructed from those explicit mathematical identities.

These are only finite algebraic support. No general-k interpolation theorem,
digit/tag/carry estimate, arithmetic upper bound, or T33 completion is claimed.
No tensor endpoint or Riemann-hypothesis premise is imported.
-/

open scoped BigOperators

namespace Zeta23.Step4Compression.Native.TensorComparison.Digits

variable {R : Type*} [CommRing R]

/-- The source bit polynomial, summed over `k ≤ u < 2*k`. -/
def bitPolynomial (k : ℕ) (x : R) : R :=
  ∑ u ∈ Finset.range (2 * k),
    if k ≤ u then
      (Nat.choose (2 * k - 1) u : R) *
        x ^ u * (1 - x) ^ (2 * k - 1 - u)
    else 0

private theorem idempotent_pow_succ (M : R) (hM : M ^ 2 = M) (n : ℕ) :
    M ^ (n + 1) = M := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← pow_two, hM]

/-- The actual k = 2 polynomial has a factor `x²`. -/
theorem bit2_zero_multiplicity (x : R) :
    bitPolynomial 2 x = x ^ 2 * (3 - 2 * x) := by
  norm_num [bitPolynomial, Finset.sum_range_succ, Nat.choose]
  ring

/-- The actual k = 2 polynomial minus one has a factor `(1-x)²`. -/
theorem bit2_one_flatness (x : R) :
    bitPolynomial 2 x - 1 = -(1 - x) ^ 2 * (1 + 2 * x) := by
  rw [bit2_zero_multiplicity]
  ring

/-- The k = 2 identity modulo the idempotence relation `M²=M`. -/
theorem bit2_idempotent_taylor (M Y : R) (hM : M ^ 2 = M) :
    bitPolynomial 2 (M + Y) = M + 3 * (1 - 2 * M) * Y ^ 2 - 2 * Y ^ 3 := by
  rw [bit2_zero_multiplicity]
  have h3 : M ^ 3 = M := idempotent_pow_succ M hM 2
  ring_nf
  simp only [hM, h3]
  ring

/-- The actual k = 3 polynomial has a factor `x³`. -/
theorem bit3_zero_multiplicity (x : R) :
    bitPolynomial 3 x = x ^ 3 * (10 - 15 * x + 6 * x ^ 2) := by
  norm_num [bitPolynomial, Finset.sum_range_succ, Nat.choose]
  ring

/-- The actual k = 3 polynomial minus one has a factor `(1-x)³`. -/
theorem bit3_one_flatness (x : R) :
    bitPolynomial 3 x - 1 = -(1 - x) ^ 3 * (1 + 3 * x + 6 * x ^ 2) := by
  rw [bit3_zero_multiplicity]
  ring

/-- The k = 3 identity modulo the idempotence relation `M²=M`. -/
theorem bit3_idempotent_taylor (M Y : R) (hM : M ^ 2 = M) :
    bitPolynomial 3 (M + Y) =
      M + 10 * Y ^ 3 - 15 * (1 - 2 * M) * Y ^ 4 + 6 * Y ^ 5 := by
  rw [bit3_zero_multiplicity]
  have h3 : M ^ 3 = M := idempotent_pow_succ M hM 2
  have h4 : M ^ 4 = M := idempotent_pow_succ M hM 3
  have h5 : M ^ 5 = M := idempotent_pow_succ M hM 4
  ring_nf
  simp only [hM, h3, h4, h5]
  ring

/-- Exact first tight slope difference used by the retained Dwork control. -/
theorem dwork_first_tight_slope (p : R) :
    (p ^ 2 - 1) - 2 * (p - 1) = (p - 1) ^ 2 := by
  ring

end Zeta23.Step4Compression.Native.TensorComparison.Digits
