import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedDiagonalPrice

/-! Independent pre-candidate expectations for actual finite-pool reselection.
Only unchanged baseline modules are imported. The actual depth/rank estimates
are explicit hypotheses, not claimed supplied by this fixture. -/
noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

namespace R3S34PlusExpected

def selected_two_tier_prefix_expected {P : Parameters} (D : Data P)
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
    (hF : ∀ x ∈ F, cost x ≤ τ) (hE : ∀ x ∈ E, cost x ≤ H) : Prop :=
  ∃ w : M48SelectedPrefix D, w.q = q ∧ w.t = t ∧
    w.n = finrank ℂ ↥(Submodule.span ℂ (E : Set D.rows)) ∧
    (∀ i, w.y i ∈ E) ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
      exp (w.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d))) ∧
    ∑ i, cost (w.y i) ≤
      (finrank ℂ ↥(Submodule.span ℂ (F : Set D.rows)) : ℝ)*τ +
      ((finrank ℂ ↥(Submodule.span ℂ (E : Set D.rows)) : ℝ)-
        (finrank ℂ ↥(Submodule.span ℂ (F : Set D.rows)) : ℝ))*H

def selected_two_tier_exact_short_expected {P : Parameters} (D : Data P)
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
      5*D.rowDim*log (1+D.b^2)*D.budget) : Prop :=
  ExactShort D

end R3S34PlusExpected
