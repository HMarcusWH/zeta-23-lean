import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! Proposed primary expected statements, using only existing source
contracts and definitions. Authored from the literal Data specifications
and the M24 quantitative statement. Not elaborated or independently frozen
in a repository commit yet. Do not treat as qualification receipts. -/
noncomputable section
open Module Finset Real LinearMap Submodule Parameters LevelPlaces.LevelForm
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Step4PR333Expected.ContinuationM24Data

def LiteralPreimage : Prop :=
  ∀ {P} (D : Data P),
    0<D.rowDim ∧ (1-5*(D.b^4)⁻¹)*(finrank ℂ D.Column:ℝ)≤D.rowDim ∧
    ∀ F : Submodule ℂ D.rows, ∃ s : D.G,
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((D.rowDim:ℝ)-finrank ℂ F-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*((D.rowDim:ℝ)-finrank ℂ F))-
        2*(D.b^4)⁻¹*D.rowDim)≤
      (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))

def DirectEnough : Prop := ∀ {P} (D : Data P), ExactEnough D

def StrongSelection : Prop :=
  ∀ {P} (D : Data P), ∃ t : Finset D.G,
    (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*Real.log D.b+finrank ℂ D.Column ∧
    (1-104/D.b^4)*D.rowDim≤finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range)

def ExactShortAttributed : Prop := ∀ {P} (D : Data P), ExactShort D

def StrongShortAttributed : Prop :=
  ∀ {P} (D : Data P), ∃ (t : Finset D.G) (n : ℕ) (y : Fin n → D.rows),
      LinearIndependent ℂ y ∧ n=finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) ∧
      (∀ i,y i∈(⨆ s ∈ t,(D.projectedPoincare s).range)) ∧
      (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*Real.log D.b+finrank ℂ D.Column ∧
      (1-104/D.b^4)*D.rowDim≤n ∧
      D.IndexLe y (t.card*finrank ℂ D.Column*D.budget) ∧
      ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp (n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget))

def RamifiedRange : Prop :=
  ∀ {P} (D : Data P) (s : D.G), (D.projectedPoincare s).range =
      (D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.ramifyingOp .univ).range

def ActualGain : Prop :=
  ∀ {P} (D : Data P) (F : Submodule ℂ D.rows) (s : D.G),
    (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))-
      D.f*(D.N-1:ℝ)⁻¹*finrank ℂ D.Column ≤
      (finrank ℂ ↥(F⊔(D.projectedPoincare s).range):ℝ)-finrank ℂ F

def SelectedShortAttributed : Prop :=
  ∀ {P} (D : Data P) (t : Finset D.G), ∃ (n : ℕ) (y : Fin n → D.rows),
      LinearIndependent ℂ y ∧
      n=finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) ∧
      (∀ i,y i∈(⨆ s ∈ t,(D.projectedPoincare s).range)) ∧
      D.IndexLe y (t.card*finrank ℂ D.Column*D.budget) ∧
      ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp (n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget))

end Step4PR333Expected.ContinuationM24Data
