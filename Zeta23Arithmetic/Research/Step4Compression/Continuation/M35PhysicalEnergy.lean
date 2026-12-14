import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35ActualMetric
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35ProjectionEnergy
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PhysicalEnergyDefs

/-! M35: preserve the actual Petersson norm in the half-coverage receipt.
The weaker M28 coordinate-only StrongHalfCoverage does not by itself
imply this proposition. The M28 paper-level trace proof supplies its
mathematical basis; exact source instantiation is still outstanding.
Uncompiled candidate. -/
noncomputable section
open Module Fintype Submodule LinearMap
open scoped InnerProductSpace BigOperators Fint
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Transfer the half-receipt before specializing the arithmetic carriers.
The two submodules supply their original inherited Hilbert structures.
The positive scale, high-space dimension and actual mapped ranges are
retained, without any further hypothesis on the metric. -/
private theorem m35_lifted_energy_from_metric
    {W V I : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype I] [Nonempty I]
    (W₀ : Submodule ℂ W) (V₀ : Submodule ℂ V)
    [FiniteDimensional ℂ (↥W₀)] [FiniteDimensional ℂ (↥V₀)]
    (T : ↥W₀ →ₗ[ℂ] ↥V₀) (hinj : Function.Injective T)
    (R : I → Submodule ℂ W₀) (d c : ℕ) (b : ℝ)
    (half : 0 < d ∧ 0 < c ∧ 1000 ≤ b ∧
      ∃ H : Submodule ℂ W₀, (1-81/b^4)*(d:ℝ)≤finrank ℂ H ∧
        ∀ x : W₀, ((c:ℝ)/(2*d))*‖H.starProjection x‖^2≤
          (∑ s : I,‖(R s).starProjection x‖^2)/(card I:ℝ))
    (metric : ∃ t : ℝ, 0<t ∧ ∀ x : W₀,
      (198/199:ℝ)*t*‖x‖^2≤‖T x‖^2 ∧
      ‖T x‖^2≤(200/199:ℝ)*t*‖x‖^2) :
    0 < d ∧ 0 < c ∧ 1000 ≤ b ∧
      ∃ H : Submodule ℂ V₀, (1-81/b^4)*(d:ℝ)≤finrank ℂ H ∧
        ∀ y : V₀, (99/200:ℝ)*((c:ℝ)/d)*‖H.starProjection y‖^2≤
          (∑ s : I,‖((R s).map T).starProjection y‖^2)/(card I:ℝ) := by
  obtain ⟨hd,hc,hb,H,hH,henergy⟩ := half
  obtain ⟨t,ht,hnorm⟩ := metric
  let l : ℝ := (198/199:ℝ)*t
  let u : ℝ := (200/199:ℝ)*t
  let mu : ℝ := (c:ℝ)/(2*d)
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hmu : 0 ≤ mu := by dsimp [mu]; positivity
  have hprice := m35_energy_transfer T l u mu hl hu hmu R H hnorm henergy
  have he : mu*l/u=(99/200:ℝ)*((c:ℝ)/d) := by
    dsimp [mu,l,u]
    have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    field_simp [ht.ne',hd'] <;> ring
  rw [he] at hprice
  have hdim : finrank ℂ (H.map T)=finrank ℂ H := by
    let f := T.comp H.subtype
    have hi : Function.Injective f := hinj.comp H.subtype_injective
    have hr : f.range=H.map T := by simp [f,LinearMap.range_comp]
    exact (congrArg (fun K : Submodule ℂ V₀ => finrank ℂ ↥K)
      hr).symm.trans (LinearEquiv.ofInjective f hi).finrank_eq.symm
  exact ⟨hd,hc,hb,H.map T,by rw [hdim]; exact hH,hprice⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Data
variable {P} (D : Data P)

/-- The retained theta map is injective on the actual rows. -/
lemma m35_lift_map_injective : Function.Injective D.m35LiftMap :=
  D.m47_lift_map_injective

lemma m35_lifted_dim : finrank ℂ D.m35LiftedRows = D.rowDim :=
  D.m47_lifted_dim

/-- The physical half-receipt transfers using the new metric candidate.
No extra condition-number, angle or cross-band hypothesis is used.
The actual Petersson receipt remains an explicit premise. -/
lemma m35_actual_lifted_energy (h : D.M35PeterssonHalfReceipt) : D.M35LiftedEnergyReceipt := by
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  letI : NormedAddCommGroup (↥(D.principalForms (D.spaceY 0))) :=
    (D.principalForms (D.spaceY 0)).normedAddCommGroup
  letI : InnerProductSpace ℂ (↥(D.principalForms (D.spaceY 0))) :=
    Submodule.innerProductSpace (D.principalForms (D.spaceY 0))
  letI : FiniteDimensional ℂ (↥D.rows) :=
    FiniteDimensional.of_finrank_pos (show 0 < finrank ℂ D.rows from h.1)
  letI : FiniteDimensional ℂ (↥D.m35LiftedRows) := D.m35LiftEquiv.finiteDimensional
  exact m35_lifted_energy_from_metric D.rows D.m35LiftedRows D.m35LiftMap
    D.m35_lift_map_injective (fun s : D.G => (D.projectedPoincare s).range)
    D.rowDim (finrank ℂ D.Column) D.b h D.m35_actual_rows_metric_candidate
end Data
