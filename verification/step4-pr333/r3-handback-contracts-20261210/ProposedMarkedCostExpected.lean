import Zeta23Arithmetic.New.Columns.MarkedPrimeType

/-!
PROPOSED literal expectations only, pending root review and a separate freeze.
No candidate proof, no compilation, no root registration or admission.

The two bounds use the retained individual marked-operator HasType and the
actual admissible scales; they do not import a future candidate. Arithmetic
attribution: Levent Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/

noncomputable section
open Finset Module Parameters

namespace R3S4FollowupMarkedCostProposed

/-- Bound on the literal replicated list of actual marked-operator costs.
The bound contains no local place or marked-set dependence. -/
def rawProductCostCap : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ),
    ((List.replicate D.m Λ.attach.toList).flatten.map fun u =>
      (128 * (D.markExponent u.1 : ℝ) *
          (D.logB / ((D.m : ℝ) * (p : ℝ))) +
        1 / D.x ^ 14 * (D.jetCeil p : ℝ) + D.x ^ 40) *
          (finrank ℂ D.Column : ℝ)).sum ≤
      ((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) *
        (finrank ℂ D.Column : ℝ)

/-- The actual product's source index, with the same cap and cutoff.
The natural exponent in HasType remains local; its real cap is uniform. -/
def sharpenedMarkedHasType : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ),
    HasType (p : embValRing) (Data.integralColumns (D := D)) (D.jetCeil p)
      ((Λ.attach.toList.map hΛ.markOperator).prod ^ D.m)
      (((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) *
        (finrank ℂ D.Column : ℝ))

end R3S4FollowupMarkedCostProposed
