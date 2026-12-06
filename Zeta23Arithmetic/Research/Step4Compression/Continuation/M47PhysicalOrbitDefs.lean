import Zeta23Arithmetic.New.Exchange.ChainNorms
import Zeta23Arithmetic.New.Endgame.ShortAndEnough
import Zeta23Arithmetic.New.Seesaw.GradingsOfY

/-! Carrier constructions factored from the archived M47 physical orbit.
Alpöge / Claude / Anthropic, Apache-2.0, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207. -/
noncomputable section
open Module Matrix Space LevelPlaces ComplexInnerProductSpace Submodule LinearMap
open scoped InnerProductSpace BigOperators
namespace Data
variable {P} (D : Data P)

/-- The identity used by the physical metric is the empty-support trivial
tame character, the underlying tame character of the trivial twist. -/
instance m47TameCharOne : One D.TameChar := ⟨TameChar.one⟩

example : (1 : D.TameChar) = (1 : D.MFoldTwist).toTwist.toTameChar := rfl

/-- The actual target is the range of the theta lift, with its inherited
inner product, not an arbitrary norm on the coordinate vector space. -/
abbrev m47LiftedRows := (D.Θ 1).range

abbrev m47LiftMap : D.rows →ₗ[ℂ] D.m47LiftedRows := (D.Θ 1).rangeRestrict

/-- Exact change of physical carrier, retaining the actual map. -/
def m47LiftEquiv : D.rows ≃ₗ[ℂ] D.m47LiftedRows :=
  LinearEquiv.ofBijective D.m47LiftMap ⟨(by
    intro x y h
    exact D.rows.subtype_injective ((D.iotaAtLevel_injective 1) (congrArg Subtype.val h))),
    fun ⟨y,hy⟩ => by obtain ⟨x,hx⟩ := hy; exact ⟨x,Subtype.ext hx⟩⟩

/-- The actual group action on the central good range, by restriction. -/
def m47RowRep : D.G →* End ℂ D.rows where
  toFun s := (D.principalRep (D.spaceY 0) s).restrict (fun x hx=>by
    obtain ⟨y,rfl⟩ := hx
    let rho := D.principalRep (D.spaceY 0)
    have h := (D.isCentralProj_e₀.2.commute (MonoidAlgebra.of ℂ _ s)).map rho.asAlgebraHom
    have he : rho s * rho.asAlgebraHom D.e₀ = rho.asAlgebraHom D.e₀ * rho s := by
      simpa only [Representation.asAlgebraHom_of] using h.eq
    exact ⟨rho s y, (congrArg (fun A : End ℂ (D.principalForms (D.spaceY 0)) => A y) he).symm⟩)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change D.principalRep (D.spaceY 0) 1 x.1 = x.1
    rw [map_one, Module.End.one_apply]
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change D.principalRep (D.spaceY 0) (s * t) x.1 =
      D.principalRep (D.spaceY 0) s (D.principalRep (D.spaceY 0) t x.1)
    rw [map_mul, Module.End.mul_apply]

/-- Conjugate the representation by the actual theta-to-range equivalence,
not by a chosen groupLift homomorphism. -/
def m47PhysicalRep : D.G →* End ℂ D.m47LiftedRows where
  toFun s := D.m47LiftEquiv.toLinearMap.comp ((D.m47RowRep s).comp D.m47LiftEquiv.symm.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro z
    change D.m47LiftEquiv (D.m47RowRep 1 (D.m47LiftEquiv.symm z)) = z
    rw [map_one, Module.End.one_apply, LinearEquiv.apply_symm_apply]
  map_mul' s t := by
    apply LinearMap.ext
    intro z
    change D.m47LiftEquiv (D.m47RowRep (s * t) (D.m47LiftEquiv.symm z)) =
      D.m47LiftEquiv (D.m47RowRep s (D.m47LiftEquiv.symm
        (D.m47LiftEquiv (D.m47RowRep t (D.m47LiftEquiv.symm z)))))
    rw [map_mul, Module.End.mul_apply, LinearEquiv.symm_apply_apply]

end Data
