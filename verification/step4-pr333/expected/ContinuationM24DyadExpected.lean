import Zeta23Arithmetic.New.Heights.OneDeterminant

/-! Provisional statement-only challenge. Transcribed from the M24 candidate declaration
headers, without importing those proof bodies. Not an independently reviewed type,
not an elaborated digest, and not proof authority. -/
noncomputable section
open Module Classical Complex EuclideanSpace Finset Fintype InnerProductSpace LinearMap Submodule OrthonormalBasis Real
open scoped BigOperators
namespace Step4PR333Expected.ContinuationM24Dyad

def FrameTotal : Prop :=
  ∀ {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (P : EuclideanSpace ℂ ι →ₗ[ℂ] V) (ε : ℝ)
    (h : ∑ i, ‖(P.adjoint ∘ₗ P-1) (.single i 1)‖ ≤ ε),
    (Fintype.card ι:ℝ)-ε ≤ ∑ i, ‖P (.single i 1)‖^2 ∧
    (∑ i, ‖P (.single i 1)‖^2) ≤ (Fintype.card ι:ℝ)+ε

def DyadProjectionMass : Prop :=
  ∀ {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (A : Submodule ℂ V) (v : ι → V),
    (⟪dyadSum (stdOrthonormalBasis ℂ V) v,
      dyadSum (stdOrthonormalBasis ℂ V)
        (fun i => (stdOrthonormalBasis ℂ A i : V))⟫_ℂ).re =
      ∑ i, ‖A.orthogonalProjectionOnto (v i)‖^2

def NestedDyads : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (F W : Submodule ℂ V) (h : F≤W),
    (⟪dyadSum (stdOrthonormalBasis ℂ V)
        (fun i => (stdOrthonormalBasis ℂ F i : V)),
      dyadSum (stdOrthonormalBasis ℂ V)
        (fun i => (stdOrthonormalBasis ℂ W i : V))⟫_ℂ).re = finrank ℂ F

def CenteredMissingMass : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (U W F : V) (c d f e : ℝ)
    (hc : 0<c) (hd : 0<d) (he : 0≤e) (hf : f≤d)
    (hW : ‖W‖^2=d) (hF : ‖F‖^2=f) (hWF : (⟪W,F⟫_ℂ).re=f)
    (hU : ‖U‖^2≤(1+9*e)*c^2/d)
    (hUW : (1-5*e)*c≤(⟪U,W⟫_ℂ).re),
    (c/d)*(d-f-Real.sqrt (19*e*d*(d-f)))≤(⟪U,W-F⟫_ℂ).re

end Step4PR333Expected.ContinuationM24Dyad
