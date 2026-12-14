import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitDefs

/-! M47 isolated physical covariance source. Extracted (and namespaced by
m47) from the exact archived M35ActualMetric, M35PhysicalEnergy and
M35ActualOrbit candidates. Not new independent arithmetic; the retained
Alpöge / Claude / Anthropic source is Apache-2.0, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207. The new Rallis near-scalar metric
modules are not needed for this covariance proof. Uncompiled. -/
noncomputable section
open Module Matrix Space LevelPlaces ComplexInnerProductSpace Submodule LinearMap Representation
open scoped InnerProductSpace BigOperators
namespace Data
variable {P} (D : Data P)

/-- Actual theta injectivity; do not invoke the old row-positivity or
spread theorem. -/
lemma m47_theta_injective : Function.Injective (D.Θ 1) :=
  (D.iotaAtLevel_injective 1).comp D.rows.subtype_injective

lemma m47_lift_map_injective : Function.Injective D.m47LiftMap := by
  intro x y h
  exact D.m47_theta_injective (congrArg Subtype.val h)

lemma m47_lifted_dim : finrank ℂ D.m47LiftedRows = D.rowDim :=
  D.m47LiftEquiv.finrank_eq.symm

/-- The good projector commutes with the literal principal-level action. -/
lemma m47_good_commute (s : D.G) (x : D.principalForms (D.spaceY 0)) :
    let R := (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀
    R (D.principalRep _ s x)=D.principalRep _ s (R x) := by
  let rho := D.principalRep (D.spaceY 0)
  have h := (D.isCentralProj_e₀.2.commute (MonoidAlgebra.of ℂ _ s)).map rho.asAlgebraHom
  have he : rho s*(rho.asAlgebraHom D.e₀)=(rho.asAlgebraHom D.e₀)*rho s := by
    simpa [asAlgebraHom_of] using h.eq
  exact (congrArg (fun A : End ℂ (D.principalForms (D.spaceY 0))=>A x) he).symm

lemma m47_row_rep_coe (s : D.G) (x : D.rows) :
    (D.m47RowRep s x).1=D.principalRep (D.spaceY 0) s x.1 := rfl

/-- The actual ramified Poincare maps are translates of the identity map,
including the unchanged group-order scalar and seesaw inclusion. -/
lemma m47_actual_orbit_maps (s : D.G) :
    D.projectedPoincare s=(D.m47RowRep s).comp (D.projectedPoincare 1) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let y := D.poincare (D.scaledInclusion x)
  let R := (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀
  change (Nat.card D.G:ℂ) • R (D.principalRep _ s y)=
    D.principalRep _ s ((Nat.card D.G:ℂ) • R (D.principalRep _ 1 y))
  rw [map_one,Module.End.one_apply,map_smul,D.m47_good_commute]

/-- Pull the actual algebraic groupLift equivariance back to the analytic
form space. The final Petersson pairing is invariant under that translate. -/
lemma m47_principal_metric_invariant (s : D.G) (x y : D.principalForms (D.spaceY 0)) :
    ⟪D.iotaAtLevel 1 (D.principalRep _ s x),D.iotaAtLevel 1 (D.principalRep _ s y)⟫_ℂ =
      ⟪D.iotaAtLevel 1 x,D.iotaAtLevel 1 y⟫_ℂ := by
  let e := (D.spaceY D.m).toAlgForm D.isHCParam_Y
  let k := (D.groupLift (1:D.MFoldTwist) s).1
  have H (z : D.principalForms (D.spaceY 0)) :
      D.liftChainY 1 D.m (D.principalRep _ s z)=
        (D.spaceY D.m).formRep _ k (D.liftChainY 1 D.m z) := by
    apply e.injective
    change D.ι 1 (D.principalRep _ s z)=_
    rw [D.iota_principalRep]
    symm
    exact (D.spaceY D.m).toAlgForm_formRep D.isHCParam_Y k (D.liftChainY 1 D.m z)
  simp only [LevelPlaces.LevelForm.inner_eq_petersson (D.spaceY D.m) D.isHCParam_Y]
  change _ * _ * (D.spaceY D.m).petersson
    (ofAlgForm _ _ (D.ι 1 (D.principalRep _ s x)))
    (ofAlgForm _ _ (D.ι 1 (D.principalRep _ s y))) =
    _ * _ * (D.spaceY D.m).petersson (ofAlgForm _ _ (D.ι 1 x)) (ofAlgForm _ _ (D.ι 1 y))
  simp only [Data.ι,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Space.ofAlgForm_toAlgForm,H]
  rw [← Space.inner_eq_petersson,Space.inner_formRep,Space.inner_eq_petersson]

lemma m47_row_metric_invariant (s : D.G) (x y : D.rows) :
    ⟪D.Θ 1 (D.m47RowRep s x),D.Θ 1 (D.m47RowRep s y)⟫_ℂ =
      ⟪D.Θ 1 x,D.Θ 1 y⟫_ℂ := by
  exact D.m47_principal_metric_invariant s x.1 y.1

lemma m47_physical_rep_apply (s : D.G) (x : D.rows) :
    D.m47PhysicalRep s (D.m47LiftMap x)=D.m47LiftMap (D.m47RowRep s x) := by
  change D.m47LiftEquiv (D.m47RowRep s (D.m47LiftEquiv.symm (D.m47LiftEquiv x))) =
    D.m47LiftEquiv (D.m47RowRep s x)
  rw [LinearEquiv.symm_apply_apply]

lemma m47_physical_unitary (s : D.G) (x y : D.m47LiftedRows) :
    ⟪D.m47PhysicalRep s x,D.m47PhysicalRep s y⟫_ℂ=⟪x,y⟫_ℂ := by
  obtain ⟨a,rfl⟩ := D.m47LiftEquiv.surjective x
  obtain ⟨b,rfl⟩ := D.m47LiftEquiv.surjective y
  change ⟪D.m47PhysicalRep s (D.m47LiftMap a),D.m47PhysicalRep s (D.m47LiftMap b)⟫_ℂ = _
  rw [D.m47_physical_rep_apply,D.m47_physical_rep_apply]
  exact D.m47_row_metric_invariant s a b

/-- Physical ranges in the lifted carrier are literally the translates of
the one identity range. No approximation or change of range. -/
lemma m47_physical_range_covariance (s : D.G) :
    ((D.projectedPoincare s).range).map D.m47LiftMap =
      (((D.projectedPoincare 1).range).map D.m47LiftMap).map (D.m47PhysicalRep s) := by
  have horbit (x : D.ramifiedColumns) :
      D.projectedPoincare s x = D.m47RowRep s (D.projectedPoincare 1 x) :=
    LinearMap.congr_fun (D.m47_actual_orbit_maps s) x
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    refine ⟨D.m47LiftMap (D.projectedPoincare 1 x),⟨_,⟨x,rfl⟩,rfl⟩,?_⟩
    exact (D.m47_physical_rep_apply s (D.projectedPoincare 1 x)).trans
      (congrArg D.m47LiftMap (horbit x)).symm
  · rintro ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
    refine ⟨D.projectedPoincare s x,⟨x,rfl⟩,?_⟩
    exact (congrArg D.m47LiftMap (horbit x)).trans
      (D.m47_physical_rep_apply s (D.projectedPoincare 1 x)).symm
end Data
