import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Sign-safe joint budget receivers for S34.

All conclusions below use one set of `n`, `k`, `δ`, `Q`, `g`, `K`, and `J`.
They do not construct a short family, a completion, or an arithmetic supplier.
The scalar `Q + k*g` is the complete quotient charge, and `k*K + J` is the
defect charge against which it is compared.  In an arithmetic application the
caller must identify these quantities with one literal completion receipt.

The budget implications do not divide by `n`.  The final remainder bound
explicitly requires `0 < n` before cancelling its factor.
-/

namespace Zeta23Arithmetic.Research.Step4Compression.S34

private theorem price_le_rank_cap (k kmax A : ℝ)
    (hk : 0 ≤ k) (hkk : k ≤ kmax) :
    k*A ≤ kmax*max A 0 :=
  (mul_le_mul_of_nonneg_left (le_max_left A 0) hk).trans
    (mul_le_mul_of_nonneg_right hkk (le_max_right A 0))

/-- One paid defect budget also pays the quotient budget on the same data.
No sign hypothesis on `B + K - H - L` is needed. -/
theorem joint_defect_quotient_budgets_of_common_price
    (n d k kmax H L δ K J Q g B : ℝ)
    (hdim : n+k=d) (hk : 0 ≤ k) (hkk : k ≤ kmax)
    (hprice : Q+k*g ≤ k*K+J)
    (hbudget : kmax*max (B+K-H-L) 0 + 2*δ+J ≤ d*(B-3*L)) :
    ((2*d+n)*L+2*δ+J+k*(K-H) ≤ n*B) ∧
      ((2*d+n)*L+2*δ+Q+k*g-k*H ≤ n*B) := by
  have hrank := price_le_rank_cap k kmax (B+K-H-L) hk hkk
  subst d
  constructor
  · nlinarith only [hrank, hbudget]
  · nlinarith only [hrank, hbudget, hprice]

/-- A direct quotient-price rank cap.  The scalar loss `g` belongs inside
the sign-safe coefficient, while the fixed charge `Q` is paid once. -/
theorem joint_quotient_budget_of_rank_cap
    (n d k kmax H L δ Q g B : ℝ)
    (hdim : n+k=d) (hk : 0 ≤ k) (hkk : k ≤ kmax)
    (hbudget : kmax*max (B+g-H-L) 0 + Q+2*δ ≤ d*(B-3*L)) :
    (2*d+n)*L+2*δ+Q+k*g-k*H ≤ n*B := by
  have hrank := price_le_rank_cap k kmax (B+g-H-L) hk hkk
  subst d
  nlinarith only [hrank, hbudget]

/-- Equal complete prices identify the two rewritten budgets, including
an empty complement.  This equality does not identify geometric witnesses. -/
theorem joint_budget_equivalence_of_price_eq
    (d k H L δ K J Q g B : ℝ) (hprice : Q+k*g = k*K+J) :
    (k*(B+K-H-L)+2*δ+J ≤ d*(B-3*L)) ↔
      (k*(B-H-L)+Q+k*g+2*δ ≤ d*(B-3*L)) := by
  constructor <;> intro h <;> nlinarith only [h, hprice]

/-- Replace the index by one proved cap without choosing another family
or changing the complete quotient price. -/
theorem joint_budgets_of_common_index_cap
    (n d k kmax H L δ I K J Q g B : ℝ)
    (hdim : n+k=d) (hk : 0 ≤ k) (hkk : k ≤ kmax)
    (hindex : δ ≤ I) (hprice : Q+k*g ≤ k*K+J)
    (hbudget : kmax*max (B+K-H-L) 0 + 2*I+J ≤ d*(B-3*L)) :
    ((2*d+n)*L+2*δ+J+k*(K-H) ≤ n*B) ∧
      ((2*d+n)*L+2*δ+Q+k*g-k*H ≤ n*B) := by
  apply joint_defect_quotient_budgets_of_common_price
    n d k kmax H L δ K J Q g B hdim hk hkk hprice
  linarith only [hindex, hbudget]

/-- Cancel the positive selected rank only after the actual common
short-height, paired lower bound and both paid budgets have been supplied.
For S34, instantiate `R` with `D.m * D.remainder` and `B` with its target. -/
theorem joint_remainder_bound_of_common_height
    (n d k kmax H L V δ I K J Q g B R : ℝ)
    (hdim : n+k=d) (hn : 0 < n) (hk : 0 ≤ k) (hkk : k ≤ kmax)
    (hshort : V ≤ n*(H-R+L))
    (hlower : d*(H-2*L) ≤ V+2*δ+Q+k*g)
    (hindex : δ ≤ I) (hprice : Q+k*g ≤ k*K+J)
    (hbudget : kmax*max (B+K-H-L) 0 + 2*I+J ≤ d*(B-3*L)) :
    R ≤ B := by
  have hpaid := (joint_budgets_of_common_index_cap
    n d k kmax H L δ I K J Q g B hdim hk hkk hindex hprice hbudget).2
  have hmul : R*n ≤ B*n := by
    subst d
    nlinarith only [hshort, hlower, hpaid]
  exact (mul_le_mul_iff_right₀ hn).mp (by simpa only [mul_comm] using hmul)

end Zeta23Arithmetic.Research.Step4Compression.S34
