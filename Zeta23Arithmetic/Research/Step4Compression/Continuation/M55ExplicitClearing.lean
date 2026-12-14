/-
Copyright 2026 Marcus Hermansson and contributors.
Released under Apache 2.0.

Explicit finite clearing for the M55 local stage invariant.
The source divisibility receipt is retained from Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
This file exposes its common integer; it does not prove independence from
the source jet-integrality or grid mechanisms. Pinned replay is pending.
-/
import Zeta23Arithmetic.New.Exchange.GridMove
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ClearingArithmetic

noncomputable section

open Fintype
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Data

variable {P : Parameters} (D : Data P)

/-- One integer for both end chains, fixed before the twist, local field,
input pair, tidy support, or selected prefix. The first factor clears the
finite vacuum data and the second pays the largest permitted jet degree. -/
def m55StepClearer : ℕ :=
  (D.gProd ^ D.b₁) ^ (2 * D.f * ((2 * D.n D.m) * (2 * D.n D.m))) *
    ((D.gProd ^ D.b₁) * P.d) ^ (D.b₁ * D.r ^ 4)

theorem m55_step_clearer_ne_zero : D.m55StepClearer ≠ 0 := by
  unfold m55StepClearer
  exact m55_clearing_product_ne_zero
    (D.gProd ^ D.b₁) P.d D.f (2 * D.n D.m) (D.b₁ * D.r ^ 4)
    (NeZero.ne (D.gProd ^ D.b₁)) (NeZero.ne P.d)

/-- Every actual step denominator divides the same integer. The
divisibility needs no local unit hypothesis or step-dependent choice. -/
theorem m55_step_clearer_dvd (z : Bool) {j : ℕ} (hj : j < D.m) :
    (D.gProd ^ D.b₁) ^
        (2 * D.f * card (D.EndIndex z (j + 1) × D.EndIndex z j)) *
      ((D.gProd ^ D.b₁) * P.d) ^
        boxes (D.endWeightData z).1 (card (D.EndIndex z (j + 1))) ∣
      D.m55StepClearer := by
  have hnext := boxes_endWeightData_le (D := D) z (Nat.succ_le_of_lt hj)
  have hprev := boxes_endWeightData_le (D := D) z hj.le
  unfold m55StepClearer
  rw [Fintype.card_prod]
  exact m55_step_product_dvd
    (D.gProd ^ D.b₁) P.d D.f (2 * D.n D.m) (D.b₁ * D.r ^ 4)
    (card (D.EndIndex z (j + 1))) (card (D.EndIndex z j))
    (boxes (D.endWeightData z).1 (card (D.EndIndex z (j + 1))))
    hnext.1 hprev.1 hnext.2.1

end Data
