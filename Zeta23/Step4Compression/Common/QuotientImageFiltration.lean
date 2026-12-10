import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise

/-! Quotient images and their scalar layers over an arbitrary commutative
ring. This is the algebra used by the actual M48 joint translate map.
It does not assume a discrete valuation or identify scalar layers with
vector spaces over a residue field. -/
noncomputable section
open Submodule
open scoped Pointwise

namespace Zeta23.Step4Compression.Common

/-- A source certificate, enlarged by the actual kernel and a scalar layer,
maps onto the corresponding physical image layer. The exact kernel records
the additional source directions whose images become integral; these are
not silently identified with the certificate submodule.

Taking `a = π^k`, `b = π^(k+1)` compares successive image layers. Taking
`a = 1`, `b = 0` compares the original source and physical quotient images.
Images inside ambient quotients avoid assuming `K + ker f ≤ A`. -/
theorem quotient_image_filtration
    {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W]
    (A K : Submodule R V) (N : Submodule R W) (f : V →ₗ[R] W)
    (hK : K ≤ N.comap f) (a b : R) :
    let L := K ⊔ f.ker ⊔ b • A
    let T := N ⊔ b • A.map f
    ∃ g : (V ⧸ L) →ₗ[R] (W ⧸ T),
      (∀ x, g (L.mkQ x) = T.mkQ (f x)) ∧
      g.ker = (T.comap f).map L.mkQ ∧
      g.range = f.range.map T.mkQ ∧
      ((a • A).map L.mkQ).map g = (a • A.map f).map T.mkQ := by
  intro L T
  have hL : L ≤ T.comap f := by
    refine sup_le (sup_le ?_ ?_) ?_
    · exact hK.trans (Submodule.comap_mono le_sup_left)
    · intro x hx
      change f x ∈ T
      rw [LinearMap.mem_ker.mp hx]
      exact T.zero_mem
    · rintro x ⟨y, hy, rfl⟩
      change f (b • y) ∈ T
      rw [map_smul]
      exact (show b • A.map f ≤ T from le_sup_right)
        ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
  let g := L.mapQ T f hL
  refine ⟨g, fun _ => rfl, Submodule.ker_mapQ L T f hL,
    Submodule.range_mapQ L T f hL, ?_⟩
  change ((a • A).map L.mkQ).map (L.mapQ T f hL) = _
  rw [Submodule.map_map, Submodule.mapQ_mkQ, ← Submodule.map_map]
  congr 1
  apply le_antisymm
  · rintro y ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨f z, ⟨z, hz, rfl⟩, (f.map_smul a z).symm⟩
  · rintro y ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨a • z, ⟨z, hz, rfl⟩, f.map_smul a z⟩

end Zeta23.Step4Compression.Common
