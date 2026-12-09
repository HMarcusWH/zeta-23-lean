import Lean

/-!
Scalar certificates for the S34+.S cost audit.

These are universal ordered-ring lemmas, checked using Lean's bundled
ordered-ring interface. They do not prove any arithmetic receipt exists.
The source-specific bridge and asymptotic hypotheses are separate.
-/

namespace S34SlackAudit
open Std Lean.Grind

variable {R : Type u} [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A tagged `23/2` receipt spends at most `23/128` of the frozen budget
when `ell >= 64`. Written without division, valid in any ordered ring. -/
theorem tagged_aggregate_headroom (J n L ell : R)
    (hnL : 0 ≤ n * L) (hell : 64 ≤ ell)
    (hpaid : 2 * J ≤ 23 * n * L) :
    128 * J ≤ 23 * n * (ell * L) := by
  have h64 : (0 : R) ≤ 64 := OrderedRing.ofNat_nonneg _
  have h23 : (0 : R) ≤ 23 := OrderedRing.ofNat_nonneg _
  have h23nL : 0 ≤ 23 * (n * L) := OrderedRing.mul_nonneg h23 hnL
  have a := OrderedRing.mul_le_mul_of_nonneg_left hpaid h64
  have b := OrderedRing.mul_le_mul_of_nonneg_left hell h23nL
  grind

/-- Universal obstruction to the all-row clearance formula.

The actual source bridge has `B = budget`, `ell = logB`, `S = x^sigma`,
`E = projectedClearance p`, and `C = 18480 * 535919`.  The premise
`m*B <= C*ell^3*(E+B)` is its collision lower bound.  Once
`2*C*ell^5*S < m`, the clearance itself exceeds `ell^2*B*S`.
This compares a particular certificate price, not the minimum index.
-/
theorem coarse_clearance_over_relaxed_budget (m B C ell E S : R)
    (hB : 0 < B) (hC : 0 ≤ C) (hCell : 0 ≤ C * ell ^ 3)
    (hpoly : ell ^ 3 ≤ ell ^ 5 * S)
    (hsource : m * B ≤ C * ell ^ 3 * (E + B))
    (hgap : 2 * C * ell ^ 5 * S < m) :
    ell ^ 2 * B * S < E := by
  apply Classical.byContradiction
  intro hn
  have he : E ≤ ell ^ 2 * B * S := by grind
  have ha : E + B ≤ ell ^ 2 * B * S + B := by grind
  have hCB : 0 ≤ C * B := OrderedRing.mul_nonneg hC (by grind)
  have hu := OrderedRing.mul_le_mul_of_nonneg_left ha hCell
  have hp := OrderedRing.mul_le_mul_of_nonneg_left hpoly hCB
  have hg := OrderedRing.mul_lt_mul_of_pos_right hgap hB
  grind

end S34SlackAudit

#print axioms S34SlackAudit.tagged_aggregate_headroom
#print axioms S34SlackAudit.coarse_clearance_over_relaxed_budget
