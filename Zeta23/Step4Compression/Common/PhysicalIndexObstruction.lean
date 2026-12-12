import Zeta23Arithmetic.New.Core.ModuleIndex

/-! Zero-cost index and the missing physical-map condition.
IndexDvd, HasType and IndexDvd.of_le retain Alpöge / Claude / Anthropic
attribution, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. The singleton arguments are new supplemental proofs.
They supply no positive arithmetic price bound. -/
universe u v w

namespace Zeta23.Step4Compression.Common.PhysicalIndexObstruction

theorem indexDvd_one_iff {O : Type u} {V : Type v} [CommRing O]
    [AddCommGroup V] [Module O V] (M N : Submodule O V) :
    IndexDvd M N (1 : O) ↔ M ≤ N := by
  constructor
  · intro h x hx
    obtain ⟨A, hdet, hrow⟩ := h 1 (fun _ => x) (fun _ => hx)
    have hunit : IsUnit (A 0 0) :=
      isUnit_iff_dvd_one.mpr (by simpa using hdet)
    have hrow0 : A 0 0 • x ∈ N := by simpa using hrow 0
    obtain ⟨a, ha⟩ := hunit
    rw [← ha] at hrow0
    simpa [smul_smul] using N.smul_mem (↑(a⁻¹) : O) hrow0
  · exact IndexDvd.of_le

theorem indexDvd_map_one_iff {O : Type u} {U : Type v} {V : Type w}
    [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
    (L : Submodule O U) (N : Submodule O V) (f : U →ₗ[O] V) :
    IndexDvd (L.map f) N (1 : O) ↔ ∀ x ∈ L, f x ∈ N := by
  rw [indexDvd_one_iff]
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx

theorem identity_type_nonintegral_image {O : Type u} {U : Type v} {V : Type w}
    [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
    (L : Submodule O U) (N : Submodule O V) (f : U →ₗ[O] V)
    (π : O) (n : ℕ) (hbad : ∃ x ∈ L, f x ∉ N) :
    HasType π L n (LinearMap.id : U →ₗ[O] U) 0 ∧
      ¬ IndexDvd (L.map f) N (1 : O) := by
  have hid : HasType π L n (LinearMap.id : U →ₗ[O] U) 0 := by
    refine ⟨?_, 0, by norm_num, ?_⟩
    · simpa using (le_rfl : L ≤ L)
    · apply IndexDvd.of_le
      simpa using (le_sup_left : L ≤ L ⊔ π ^ n • L)
  refine ⟨hid, ?_⟩
  intro hi
  obtain ⟨x, hx, hfx⟩ := hbad
  exact hfx ((indexDvd_map_one_iff L N f).mp hi x hx)

theorem rational_half_scale_counterexample :
    let L : Submodule ℤ ℚ := Submodule.span ℤ {(1 : ℚ)}
    let f : ℚ →ₗ[ℤ] ℚ := (1 / 2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
    HasType (2 : ℤ) L 1 (LinearMap.id : ℚ →ₗ[ℤ] ℚ) 0 ∧
      ¬ IndexDvd (L.map f) L (1 : ℤ) := by
  let L : Submodule ℤ ℚ := Submodule.span ℤ {(1 : ℚ)}
  let f : ℚ →ₗ[ℤ] ℚ := (1 / 2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
  change HasType (2 : ℤ) L 1 (LinearMap.id : ℚ →ₗ[ℤ] ℚ) 0 ∧
    ¬ IndexDvd (L.map f) L (1 : ℤ)
  apply identity_type_nonintegral_image L L f 2 1
  refine ⟨1, Submodule.subset_span (by simp), ?_⟩
  intro h
  have hm : (1 / 2 : ℚ) ∈ Submodule.span ℤ {(1 : ℚ)} := by
    simpa [f, L] using h
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hm
  have hz' : (z : ℚ) = 1 / 2 := by simpa only [zsmul_eq_mul, mul_one] using hz
  have hq : (2 : ℚ) * (z : ℚ) = 1 := by rw [hz']; norm_num
  have hi : (2 : ℤ) * z = 1 := by exact_mod_cast hq
  omega

end Zeta23.Step4Compression.Common.PhysicalIndexObstruction
