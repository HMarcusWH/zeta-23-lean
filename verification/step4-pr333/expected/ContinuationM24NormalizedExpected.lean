import Zeta23Arithmetic.New.Heights.OneDeterminant

/-! Provisional statement-only challenge. Transcribed from the M24 candidate declaration
headers, without importing those proof bodies. Not an independently reviewed type,
not an elaborated digest, and not proof authority. -/
noncomputable section
open Module Classical Complex EuclideanSpace Finset Fintype InnerProductSpace LinearMap Submodule OrthonormalBasis Real
open scoped BigOperators
namespace Step4PR333Expected.ContinuationM24Normalized

def NormalizedPreimage : Prop :=
  ∀ {ι I V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [Nonempty I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (P : I → EuclideanSpace ℂ ι →ₗ[ℂ] V)
    (W : Submodule ℂ V) (e : ℝ)
    (hc : 0<Fintype.card ι) (he : 0≤e) (he' : 5*e<1)
    (hgram : ∀ s, ∑ i, ‖((P s).adjoint ∘ₗ P s-1) (.single i 1)‖≤e*Fintype.card ι)
    (hbad : ∀ s, ∑ i, ‖Wᗮ.orthogonalProjectionOnto (P s (.single i 1))‖^2≤4*e*Fintype.card ι)
    (henergy : ‖((Fintype.card I:ℝ)⁻¹) • ∑ s,
      dyadSum (stdOrthonormalBasis ℂ V) (fun i => P s (.single i 1))‖^2≤
        (1+9*e)*(Fintype.card ι:ℝ)^2/finrank ℂ W),
    0<finrank ℂ W ∧ (1-5*e)*(Fintype.card ι:ℝ)≤finrank ℂ W ∧
    ∀ F : Submodule ℂ W, ∃ s : I,
      ((Fintype.card ι:ℝ)/(finrank ℂ W:ℝ))*((finrank ℂ W:ℝ)-finrank ℂ F-
        Real.sqrt (19*e*finrank ℂ W*((finrank ℂ W:ℝ)-finrank ℂ F))-
        2*e*finrank ℂ W)≤
      (Fintype.card ι:ℝ)-finrank ℂ (F.comap (W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s))

end Step4PR333Expected.ContinuationM24Normalized
