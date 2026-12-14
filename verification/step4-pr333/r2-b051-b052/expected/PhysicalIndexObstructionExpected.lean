import Zeta23Arithmetic.New.Core.ModuleIndex

/-! Independent literal expectations, authored before candidate proofs.
No candidate module is imported. Supplemental only; no frozen registry changes. -/
universe u v w

namespace Zeta23.Step4Compression.Common.PhysicalIndexObstructionExpected

def indexDvd_one_iff : Prop :=
  ∀ {O : Type u} {V : Type v} [CommRing O] [AddCommGroup V] [Module O V]
    (M N : Submodule O V), IndexDvd M N (1 : O) ↔ M ≤ N

def indexDvd_map_one_iff : Prop :=
  ∀ {O : Type u} {U : Type v} {V : Type w} [CommRing O]
    [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
    (L : Submodule O U) (N : Submodule O V) (f : U →ₗ[O] V),
    IndexDvd (L.map f) N (1 : O) ↔ ∀ x ∈ L, f x ∈ N

def identity_type_nonintegral_image : Prop :=
  ∀ {O : Type u} {U : Type v} {V : Type w} [CommRing O]
    [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
    (L : Submodule O U) (N : Submodule O V) (f : U →ₗ[O] V)
    (π : O) (n : ℕ),
    (∃ x ∈ L, f x ∉ N) →
    HasType π L n (LinearMap.id : U →ₗ[O] U) 0 ∧
      ¬ IndexDvd (L.map f) N (1 : O)

def rational_half_scale_counterexample : Prop :=
  let L : Submodule ℤ ℚ := Submodule.span ℤ {(1 : ℚ)}
  let f : ℚ →ₗ[ℤ] ℚ := (1 / 2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
  HasType (2 : ℤ) L 1 (LinearMap.id : ℚ →ₗ[ℤ] ℚ) 0 ∧
    ¬ IndexDvd (L.map f) L (1 : ℤ)

end Zeta23.Step4Compression.Common.PhysicalIndexObstructionExpected
