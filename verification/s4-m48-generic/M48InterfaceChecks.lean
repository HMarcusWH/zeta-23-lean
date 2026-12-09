/- Arithmetic supplemental check only. Excluded from the generic support
workflow and its three-module stage. Requires the complete pinned
arithmetic import cone. No compilation or qualification is claimed. -/

import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix

/-! Supplementary full-domain checks for the S4 M48 interface repair.
These are explicit consumer statements, not replacement frozen fixtures.
They confer no independence on the imported credited hybrid construction.
-/
noncomputable section
open Finset Module Parameters Real Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace S4M48InterfaceChecks
variable {P : Parameters}

example (D : Data P) (ϑ : D.MFoldTwist) :
    ϑ.toTwist.levelNorm = ϑ.levelNorm := rfl

theorem unmarked_row (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hsmall : D.IsSmallNonsplit p) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.unmarkedScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (s : D.G)
    {φ : D.ramifiedColumns} (hφ : φ ∈ D.integralRamified) :
    D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι :=
  D.projected_integral_of_unmarked_scale ι hsmall vq ϑ hQ s hφ

theorem unmarked_family (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hsmall : D.IsSmallNonsplit p) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.unmarkedScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ}
    (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2 ((q : ℂ) • D.projectedPoincare ·) t D.integralRamified) :
    ∃ u : Matrix (Fin n) (Fin n) embValRing, u.det = 1 ∧
      ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι :=
  D.zero_index_of_unmarked_scale ι hsmall vq ϑ hQ t y hy

theorem unit_row (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hN : p ≠ D.N) (hd : p ≠ P.d) {q : ℚ} (hq : ‖(q : ℂ_[p])‖ = 1)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (s : D.G)
    {φ : D.ramifiedColumns} (hφ : φ ∈ D.integralRamified) :
    D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι :=
  D.projected_integral_of_unit_scale ι hN hd hq ϑ hQ s hφ

theorem empty_family (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (ϑ : D.MFoldTwist) (y : Fin 0 → D.rows) :
    ∃ u : Matrix (Fin 0) (Fin 0) embValRing, u.det = 1 ∧
      ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι :=
  D.unit_index_of_integral_family ι ϑ y (fun i => Fin.elim0 i)

theorem repeated_integral_family (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (ϑ : D.MFoldTwist) (x : D.rows) (hx : D.Θ ϑ x ∈ integralForms ι) (n : ℕ) :
    ∃ u : Matrix (Fin n) (Fin n) embValRing, u.det = 1 ∧
      ∀ i, D.Θ ϑ (∑ k, u i k • x) ∈ integralForms ι :=
  D.unit_index_of_integral_family ι ϑ (fun _ : Fin n => x) (fun _ => hx)

theorem level_family (D : Data P) (ι : PadicPlace D.N) {q : ℚ}
    (vq : ‖(q : ℂ_[D.N])‖ = ‖(D.N : ℂ_[D.N])‖ ^ D.hybridScaleExponent D.N)
    (ϑ : D.MFoldTwist) (hQ : D.N.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ}
    (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2 ((q : ℂ) • D.projectedPoincare ·) t D.integralRamified) :
    ∃ u : Matrix (Fin n) (Fin n) embValRing,
      exp (-(t.card * finrank ℂ D.Column * (D.allowedLoss D.N * log D.N))) ≤ ‖ιₚ u.det‖ ∧
      ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι :=
  D.m48_level_projected_index ι vq ϑ hQ t y hy

theorem pivot_family (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ}
    (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ J : Finset (Fin n), (∀ i ∈ J, D.Θ ϑ (y i) ∉ integralForms ι) ∧
      LinearIndependent ℂ (fun j : J => y j) ∧
      ∀ v : J → ℕ, (∀ j, v j < D.m48ProjectedClearance p →
        D.Θ ϑ ((p : embValRing)^(v j) • y j) ∈ integralForms ι) →
      ∃ A : Matrix (Fin n) (Fin n) embValRing,
        A.det = (p : embValRing)^(∑ j, min (v j) (D.m48ProjectedClearance p)) ∧
        ∀ i, D.Θ ϑ (∑ j, A i j • y j) ∈ integralForms ι :=
  D.m48_projected_family_pivots ι hp vq ϑ hQ t y hy

theorem exceptional_matrix_quantifiers (D : Data P) (w : M48SelectedPrefix D)
    (places : Finset ℕ) (price : ℕ → ℝ) :
    M48ExceptionalMatricesOn D w places price ↔
      ∀ p [Fact p.Prime], p ∈ places → ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist),
        p.Coprime ϑ.levelNorm → ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
          exp (-price p) ≤ ‖ιₚ A.det‖ ∧
          ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι := Iff.rfl

#print axioms unmarked_row
#print axioms unmarked_family
#print axioms unit_row
#print axioms empty_family
#print axioms repeated_integral_family
#print axioms level_family
#print axioms pivot_family
#print axioms exceptional_matrix_quantifiers
#print axioms Data.m48_clear_projected_row
#print axioms Data.m48_clear_projected_span
#print axioms Data.m48_projected_family_matrix
#print axioms Data.m48_projected_index_of_rank
#print axioms Data.m48_projected_index_of_tested_exponents
#print axioms Data.m48_projected_family_rank_matrix

end S4M48InterfaceChecks
