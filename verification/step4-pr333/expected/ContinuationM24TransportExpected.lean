import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! Provisional statement-only challenge. Transcribed from the M24 candidate declaration
headers, without importing those proof bodies. Not an independently reviewed type,
not an elaborated digest, and not proof authority. -/
noncomputable section
open Module Classical Complex Finset Fintype LinearMap Submodule Parameters Real
open Zeta23Arithmetic.Research.Step4Compression.Common
open scoped BigOperators
namespace Step4PR333Expected.ContinuationM24Transport

def QuotientRank : Prop :=
  ∀ {C W : Type*} [AddCommGroup C] [Module ℂ C]
    [Module.Finite ℂ C] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (B : C →ₗ[ℂ] W) (F : Submodule ℂ W),
    (finrank ℂ ↥(F⊔B.range):ℝ)-finrank ℂ F =
      (finrank ℂ C:ℝ)-finrank ℂ (F.comap B)

def RamificationScalar : Prop :=
  ∀ (b f N c : ℝ)
    (hb : 1≤b) (hf : 0≤f) (hc : 0≤c) (hN : b^9≤N-1)
    (hf' : f≤b/1000),
    f*(N-1)⁻¹*c≤c/(1000*b^4)

def PaidGain : Prop :=
  ∀ (c d t e x : ℝ) (hc : 0<c) (hd : 0<d)
    (ht : 0≤t) (he : 0≤e)
    (hx : (c/d)*(t-Real.sqrt (19*e*d*t)-(2+1/1000)*e*d)≤x),
    (19/20:ℝ)*(c/d)*(t-103*e*d)≤x

def DistinctPaidGainOfPreimage : Prop :=
  ∀ (P : Parameters) (D : Data P)
    (hc : 0<finrank ℂ D.Column) (hd : 0<D.rowDim) (hb : 1000≤D.b)
    (hpre : ∀ F : Submodule ℂ D.rows, ∃ s : D.G,
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((D.rowDim:ℝ)-finrank ℂ F-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*((D.rowDim:ℝ)-finrank ℂ F))-
        2*(D.b^4)⁻¹*D.rowDim)≤
      (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))),
    ∀ t : Finset D.G,
      (finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range):ℝ)<(1-103/D.b^4)*D.rowDim →
      ∃ i∉t, (19/20:ℝ)*((finrank ℂ D.Column:ℝ)/D.rowDim)*
        ((1-103/D.b^4)*D.rowDim-finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range))≤
        (finrank ℂ ↥(⨆ s ∈ insert i t,(D.projectedPoincare s).range):ℝ)-
          finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range)

def ExactEnoughOfPreimage : Prop :=
  ∀ (P : Parameters) (D : Data P)
    (hc : 0<finrank ℂ D.Column) (hd : 0<D.rowDim) (hb : 1000≤D.b)
    (hdc : (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim)
    (hpre : ∀ F : Submodule ℂ D.rows, ∃ s : D.G,
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((D.rowDim:ℝ)-finrank ℂ F-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*((D.rowDim:ℝ)-finrank ℂ F))-
        2*(D.b^4)⁻¹*D.rowDim)≤
      (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))),
    ExactEnough D

def StrongSelectionOfPreimage : Prop :=
  ∀ (P : Parameters) (D : Data P)
    (hc : 0<finrank ℂ D.Column) (hd : 0<D.rowDim) (hb : 1000≤D.b)
    (hdc : (1-6/D.b^4)*(finrank ℂ D.Column:ℝ)≤D.rowDim)
    (hpre : ∀ F : Submodule ℂ D.rows, ∃ s : D.G,
      ((finrank ℂ D.Column:ℝ)/D.rowDim)*((D.rowDim:ℝ)-finrank ℂ F-
        Real.sqrt (19*(D.b^4)⁻¹*D.rowDim*((D.rowDim:ℝ)-finrank ℂ F))-
        2*(D.b^4)⁻¹*D.rowDim)≤
      (finrank ℂ D.Column:ℝ)-finrank ℂ (F.comap (D.goodProjTranslate s ∘ₗ D.poincare))),
    ∃ t : Finset D.G,
      (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*Real.log D.b+finrank ℂ D.Column ∧
      (1-104/D.b^4)*D.rowDim≤finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range)

end Step4PR333Expected.ContinuationM24Transport
