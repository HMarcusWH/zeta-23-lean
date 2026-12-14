import Init

/-!
Independently specified expected types for the natural-number arithmetic in the
existing M55 clearing denominator. Freeze this fixture before publishing a
candidate proof body. This file imports no candidate proof module and contains
no proof of either target.

The source freeze alone is not compiler acceptance; qualification receipts are reported separately.
These targets concern clearing arithmetic only and do not establish Q07,
an independent quotient supplier, or a terminal mathematical claim.

Zero exponents use the usual natural-number convention `a ^ 0 = 1`, including
`0 ^ 0 = 1`. The divisibility target intentionally permits zero values of `A`
and `d`; exponent monotonicity requires no positivity assumption on either base.
-/

namespace Step4PR333Expected.M55ClearingArithmetic

def Nonzero : Prop :=
  ∀ (A d f R B : Nat),
    A ≠ 0 →
    d ≠ 0 →
    A ^ (2 * f * (R * R)) * (A * d) ^ B ≠ 0

def Divides : Prop :=
  ∀ (A d f R B u v b : Nat),
    u ≤ R →
    v ≤ R →
    b ≤ B →
    A ^ (2 * f * (u * v)) * (A * d) ^ b ∣
      A ^ (2 * f * (R * R)) * (A * d) ^ B

end Step4PR333Expected.M55ClearingArithmetic
