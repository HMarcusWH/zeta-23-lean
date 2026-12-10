import Zeta23Arithmetic.Research.Step4Compression.S34Plus.TwoTierSelection
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedTestedRowPrice

/-!
R3-03: cost-aware reselection in the actual original short-row carrier.

A basis of a designated cheap subset is extended inside the original finite
row pool. Only the remaining rank pays the expensive bound. This retains the
original rational scale, translate set, near-spanning condition and all-
embedding norm estimate, including the 2 n log d covolume gain. The resulting
strict receiver has explicit row tests and an actual filtered-rank budget;
this module does not prove that the arithmetic depth distribution meets it.

The physical map, norm estimate and level/unmarked clearance retain Alpöge /
Claude / Anthropic attribution, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
Independent literal expectations precede this source at
5487518cfee27de4d5a71aea4455c7e3f23a81a3.
-/

noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- Construct the literal selected carrier while preserving the sharp norm
and paying the shallow rank and the remaining rank at different rates. -/
theorem selected_two_tier_prefix {P : Parameters} (D : Data P)
    (q : ℚ) (hq : 0 < q)
    (hscale : ∀ p [Fact p.Prime],
      ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (t : Finset D.G)
    (hcount : (t.card : ℝ) * finrank ℂ D.Column ≤
      5 * D.rowDim * log (1+D.b^2))
    (E F : Finset D.rows) (hFE : F ⊆ E)
    (hmember : ∀ x ∈ E, x ∈ Set.image2 (fun s φ => m48ScaledMap D q s φ)
      (t : Set D.G) D.integralRamified)
    (hnorm : ∀ x ∈ E, ∀ σ, (D.Θ 1 x).normSqAt σ ≤
      exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d))
    (hnear : (1-4/D.b^2)*D.rowDim ≤
      finrank ℂ ↥(Submodule.span ℂ (E : Set D.rows)))
    (cost : D.rows → ℝ) (τ H : ℝ)
    (hF : ∀ x ∈ F, cost x ≤ τ) (hE : ∀ x ∈ E, cost x ≤ H) :
    ∃ w : M48SelectedPrefix D, w.q = q ∧ w.t = t ∧
      w.n = finrank ℂ ↥(Submodule.span ℂ (E : Set D.rows)) ∧
      (∀ i, w.y i ∈ E) ∧
      (∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
        exp (w.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d))) ∧
      ∑ i, cost (w.y i) ≤
        (finrank ℂ ↥(Submodule.span ℂ (F : Set D.rows)) : ℝ)*τ +
        ((finrank ℂ ↥(Submodule.span ℂ (E : Set D.rows)) : ℝ)-
          (finrank ℂ ↥(Submodule.span ℂ (F : Set D.rows)) : ℝ))*H := by
  classical
  obtain ⟨B, hBE, hBli, hspan, _hcheaprank, hcost⟩ :=
    finite_two_tier_cost E F hFE cost τ H hF hE
  let e : Fin B.card ≃ B := (Finset.equivFin B).symm
  let y : Fin B.card → D.rows := fun i => (e i : D.rows)
  have hy : LinearIndependent ℂ y := hBli.comp _ e.injective
  have hcard : B.card = finrank ℂ ↥(Submodule.span ℂ (E : Set D.rows)) := by
    have hc := (finrank_span_finset_eq_card hBli).symm
    rwa [hspan] at hc
  have hmem (i : Fin B.card) : y i ∈ E := hBE (e i).2
  have hsharp (σ : ℂ ≃+* ℂ) : covolumeSq (D.Θ 1 ∘ y) σ ≤
      exp (B.card*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)) := by
    apply covolumeSq_le
    intro i
    exact hnorm (y i) (hmem i) σ
  have hsum : (∑ i, cost (y i)) = ∑ x ∈ B, cost x := by
    calc
      (∑ i, cost (y i)) = ∑ x : B, cost (x : D.rows) :=
        e.sum_comp (fun x : B => cost (x : D.rows))
      _ = _ := Finset.sum_coe_sort B cost
  let w : M48SelectedPrefix D := {
    q := q
    q_pos := hq
    scale := hscale
    t := t
    count := hcount
    n := B.card
    y := y
    independent := hy
    near := by simpa only [hcard] using hnear
    member := fun i => hmember (y i) (hmem i)
    covolume := fun σ => (hsharp σ).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg P.d)))
        (Nat.cast_nonneg _))) }
  refine ⟨w, rfl, rfl, hcard, hmem, hsharp, ?_⟩
  change (∑ i, cost (y i)) ≤ _
  rw [hsum]
  exact hcost

/-- A source-specific sufficient criterion: low-cost rank plus the cost of
the remaining directions fits the original cap. One actual carrier is
constructed before all local matrices, and the level is charged once. -/
theorem selected_two_tier_exact_short {P : Parameters} (D : Data P)
    (q : ℚ) (hq : 0 < q)
    (hscale : ∀ p [Fact p.Prime],
      ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (t : Finset D.G)
    (hcount : (t.card : ℝ) * finrank ℂ D.Column ≤
      5 * D.rowDim * log (1+D.b^2))
    (E F : Finset D.rows) (hFE : F ⊆ E)
    (hmember : ∀ x ∈ E, x ∈ Set.image2 (fun s φ => m48ScaledMap D q s φ)
      (t : Set D.G) D.integralRamified)
    (hnorm : ∀ x ∈ E, ∀ σ, (D.Θ 1 x).normSqAt σ ≤
      exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d))
    (hnear : (1-4/D.b^2)*D.rowDim ≤
      finrank ℂ ↥(Submodule.span ℂ (E : Set D.rows)))
    (e : ℕ → D.rows → ℕ)
    (htest : ∀ p [Fact p.Prime], p ∈ (m48ExceptionalPlaces D).erase D.N →
      ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ x ∈ E, D.Θ ϑ ((p : embValRing)^(e p x) • x) ∈ integralForms ι)
    (τ H : ℝ)
    (hF : ∀ x ∈ F, ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
      (e p x : ℝ)*log (p : ℝ) ≤ τ)
    (hE : ∀ x ∈ E, ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
      (e p x : ℝ)*log (p : ℝ) ≤ H)
    (hcap : (t.card : ℝ)*(finrank ℂ D.Column : ℝ)*(D.allowedLoss D.N*log D.N) +
      (finrank ℂ ↥(Submodule.span ℂ (F : Set D.rows)) : ℝ)*τ +
      ((finrank ℂ ↥(Submodule.span ℂ (E : Set D.rows)) : ℝ)-
        (finrank ℂ ↥(Submodule.span ℂ (F : Set D.rows)) : ℝ))*H ≤
      5*D.rowDim*log (1+D.b^2)*D.budget) : ExactShort D := by
  classical
  let cost (x : D.rows) : ℝ :=
    ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, (e p x : ℝ)*log (p : ℝ)
  obtain ⟨w, _hq, ht, _hn, hmem, _hsharp, hcost⟩ :=
    selected_two_tier_prefix D q hq hscale t hcount E F hFE hmember hnorm hnear
      cost τ H hF hE
  have hsum : (∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
      ((∑ i, e p (w.y i) : ℕ) : ℝ)*log (p : ℝ)) = ∑ i, cost (w.y i) := by
    dsimp [cost]
    simp_rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  apply selected_tested_row_exact_short D w (fun p i => e p (w.y i))
  · intro p _ hp ι ϑ hQ i
    exact htest p hp ι ϑ hQ (w.y i) (hmem i)
  · unfold selectedDiagonalLevelPrice
    rw [ht, hsum]
    have hbound := add_le_add_left hcost
      ((t.card : ℝ)*(finrank ℂ D.Column : ℝ)*(D.allowedLoss D.N*log D.N))
    exact hbound.trans (by simpa only [add_assoc] using hcap)

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
