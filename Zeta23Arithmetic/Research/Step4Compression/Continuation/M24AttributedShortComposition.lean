import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24AttributedShortNormalization
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24LiteralDataPreimage

/-! Costed attributed reconstruction baseline only; no strict S34+ cut
or independent RH terminal claim. Uncompiled. -/

noncomputable section
open Parameters
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Exact short-family supplier statement, obtained by composing the
new direct-enough candidate with the attributed normalization refactor.
The original short-family and spread proof values are not invoked; the
original arithmetic mechanism is explicitly credited and retained. -/
lemma Data.m24_exact_short_attributed_candidate {P} (D : Data P) : ExactShort D :=
  m24_exact_short_attributed_of_enough P D D.m24_exact_enough_candidate

open Finset Module Submodule Real LevelPlaces.LevelForm

/-- Preserve one actual selected family and its stronger rank/index prices
for the later common-completion/aggregate step. Attributed normalization
baseline; no common integral complement is asserted here. -/
lemma Data.m24_strong_short_attributed_candidate {P} (D : Data P) :
    ∃ (t : Finset D.G) (n : ℕ) (y : Fin n → D.rows),
      LinearIndependent ℂ y ∧ n=finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) ∧
      (∀ i,y i∈(⨆ s ∈ t,(D.projectedPoincare s).range)) ∧
      (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*Real.log D.b+finrank ℂ D.Column ∧
      (1-104/D.b^4)*D.rowDim≤n ∧
      D.IndexLe y (t.card*finrank ℂ D.Column*D.budget) ∧
      ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp (n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)) := by
  obtain ⟨t,ht,hr⟩ := D.m24_strong_selection_candidate
  obtain ⟨n,y,hi,hn,hy,hI,hV⟩ := m24_selected_short_attributed D t
  rw [← hn] at hr
  exact ⟨t,n,y,hi,hn,hy,ht,hr,hI,hV⟩
