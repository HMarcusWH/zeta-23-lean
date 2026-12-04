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
  obtain ⟨hd,hc,hb,H,hH,henergy⟩ := h
  obtain ⟨t,ht,hm⟩ := D.m35_actual_rows_metric_candidate
  let l : ℝ := (198/199:ℝ)*t
  let u : ℝ := (200/199:ℝ)*t
  let mu : ℝ := (finrank ℂ D.Column:ℝ)/(2*D.rowDim)
  have hnorm (x : D.rows) : l*‖x‖^2≤‖D.m35LiftMap x‖^2 ∧
      ‖D.m35LiftMap x‖^2≤u*‖x‖^2 := hm x
  have hprice := m35_energy_transfer D.m35LiftMap l u mu (by dsimp [l]; positivity)
    (by dsimp [u]; positivity) (by dsimp [mu]; positivity)
    (fun s : D.G => (D.projectedPoincare s).range) H hnorm henergy
  have he : mu*l/u=(99/200:ℝ)*((finrank ℂ D.Column:ℝ)/D.rowDim) := by
    dsimp [mu,l,u]
    have hd' : (D.rowDim:ℝ)≠0 := by exact_mod_cast hd.ne'
    field_simp [ht.ne',hd'] <;> ring
  rw [he] at hprice
  have hdim : finrank ℂ (H.map D.m35LiftMap)=finrank ℂ H := by
    let f := D.m35LiftMap.comp H.subtype
    have hi : Function.Injective f := D.m35_lift_map_injective.comp H.subtype_injective
    have hr : f.range=H.map D.m35LiftMap := by simp [f,LinearMap.range_comp]
    rw [←hr]
    exact (LinearEquiv.ofInjective f hi).finrank_eq.symm
  exact ⟨hd,hc,hb,H.map D.m35LiftMap,by rw [hdim]; exact hH,hprice⟩
end Data
