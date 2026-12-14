/-
Copyright 2026 Marcus Hermansson and contributors.
Released under Apache 2.0.

Natural-number arithmetic for a common M55 clearing product.
-/
import Init

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The common clearing product is nonzero when its two bases are nonzero. -/
theorem m55_clearing_product_ne_zero
    (A d f R B : Nat) (hA : A ≠ 0) (hd : d ≠ 0) :
    A ^ (2 * f * (R * R)) * (A * d) ^ B ≠ 0 :=
  Nat.mul_ne_zero
    (Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero hA)))
    (Nat.ne_of_gt
      (Nat.pow_pos
        (Nat.mul_pos (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hd))))

/-- Every product with bounded ranks and degree divides the common product. -/
theorem m55_step_product_dvd
    (A d f R B u v b : Nat)
    (hu : u ≤ R) (hv : v ≤ R) (hb : b ≤ B) :
    A ^ (2 * f * (u * v)) * (A * d) ^ b ∣
      A ^ (2 * f * (R * R)) * (A * d) ^ B :=
  Nat.mul_dvd_mul
    (Nat.pow_dvd_pow A
      (Nat.mul_le_mul_left (2 * f) (Nat.mul_le_mul hu hv)))
    (Nat.pow_dvd_pow (A * d) hb)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
