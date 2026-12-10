import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitCore

/-!
R3 S4: the actual physical source filtration is independent of the translate.

The proof uses the actual principal-level action, its theta-lift equivariance,
and integral `groupLift`, rather than an arbitrary change of complex basis.
It keeps one rational q throughout. The marked depth is chosen once before
all translates and all permitted multifold twists, at a fixed place and full
mark. No uniformity across places, determinant depth-mass cap, or independent
M48 normalization is concluded. The last theorem uses the actual sum map;
its kernel includes cross-translate cancellation and is not replaced by a
product of individual kernels.

The R2 physical bridge and M47 actual covariance are retained source inputs,
not newly qualified results. The old final index/short-form suppliers are not
used as proof terms by these bodies. Their complete transitive qualification
is a separate required gate.

Retained arithmetic attribution: Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace Data
variable {P : Parameters} (D : Data P)

private lemma m48_scaled_projected_apply (q : ℚ) (s : D.G)
    (φ : D.ramifiedColumns) :
    ((q : ℂ) • D.projectedPoincare s) φ =
      D.m47RowRep s (((q : ℂ) • D.projectedPoincare 1) φ) := by
  rw [D.m47_actual_orbit_maps]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]

private lemma m48_row_rep_inv_apply (s : D.G) (x : D.rows) :
    D.m47RowRep s⁻¹ (D.m47RowRep s x) = x := by
  calc
    _ = D.m47RowRep (s⁻¹ * s) x :=
      (LinearMap.congr_fun (map_mul D.m47RowRep s⁻¹ s) x).symm
    _ = x := by simp

/-- Translation by the actual principal representation preserves the local
theta-integral row lattice. This uses the integral finite group lift, not
only invertibility of a complex linear map. -/
private lemma m48_row_rep_integral {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (ϑ : D.MFoldTwist) (s : D.G) (x : D.rows)
    (hx : D.Θ ϑ x ∈ integralForms ι) :
    D.Θ ϑ (D.m47RowRep s x) ∈ integralForms ι := by
  intro g
  change weylGauge D.columnsY (D.lastEntry D.m) g
    ((D.ι ϑ (D.principalRep (D.spaceY 0) s x.1)).1 g) ≤ 1
  rw [D.iota_principalRep]
  change weylGauge D.columnsY (D.lastEntry D.m) g
    ((D.ι ϑ x.1).1 (g * D.groupLift ϑ s)) ≤ 1
  rw [← weylGauge_mul g (Kf_le_localLevel (D.groupLift ϑ s).2)]
  exact hx _

private lemma m48_row_rep_integral_iff {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (ϑ : D.MFoldTwist) (s : D.G) (x : D.rows) :
    D.Θ ϑ (D.m47RowRep s x) ∈ integralForms ι ↔ D.Θ ϑ x ∈ integralForms ι := by
  constructor
  · intro hx
    have h := D.m48_row_rep_integral ι ϑ s⁻¹ (D.m47RowRep s x) hx
    simpa only [D.m48_row_rep_inv_apply] using h
  · exact D.m48_row_rep_integral ι ϑ s x

/-- All translates have the same actual scaled source kernel. No nonzero
scale premise is needed; the equality includes q = 0. -/
theorem m48_scaled_projected_kernel_eq {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) (q : ℚ) (s : D.G) :
    (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing).ker =
      (((q : ℂ) • D.projectedPoincare 1).restrictScalars embValRing).ker := by
  ext φ
  change ((q : ℂ) • D.projectedPoincare s) φ = 0 ↔
    ((q : ℂ) • D.projectedPoincare 1) φ = 0
  rw [D.m48_scaled_projected_apply]
  constructor
  · intro h
    have hi := congrArg (D.m47RowRep s⁻¹) h
    simpa only [D.m48_row_rep_inv_apply, map_zero] using hi
  · intro h
    rw [h, map_zero]

/-- The entire actual physical denominator preimage is translate invariant.
Consequently every scalar-preimage layer and every intersection over allowed
twists can be tested at the identity translate. The image submodules of
different translates are not asserted equal. -/
theorem m48_physical_source_preimage_eq {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) (q : ℚ) (ϑ : D.MFoldTwist) (s : D.G) :
    ((integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)).comap
        (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing) =
      ((integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)).comap
        (((q : ℂ) • D.projectedPoincare 1).restrictScalars embValRing) := by
  ext φ
  change D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι ↔
    D.Θ ϑ (((q : ℂ) • D.projectedPoincare 1) φ) ∈ integralForms ι
  rw [D.m48_scaled_projected_apply]
  exact D.m48_row_rep_integral_iff ι ϑ s _

/-- One least marked-source depth works for every actual translate and every
permitted twist. Minimality is in K + ker f at the identity translate; it is
not asserted to be the optimum physical denominator. The place and mark
remain fixed before this depth is chosen. -/
theorem m48_marked_universal_source_depth {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (φ : D.ramifiedColumns)
    (hφ : (φ : D.Column) ∈ (Data.integralColumns (D := D) :
      Submodule embValRing D.Column)) :
    let S : Submodule embValRing D.Column :=
      Data.integralColumns.map ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
        (p : embValRing)^D.jetCeil p • Data.integralColumns
    let K := S.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let f := (((q : ℂ) • D.projectedPoincare 1).restrictScalars embValRing)
    ∃ e : ℕ, e ≤ D.jetCeil p ∧ (p : embValRing)^e • φ ∈ K ⊔ f.ker ∧
      (∀ j < e, (p : embValRing)^j • φ ∉ K ⊔ f.ker) ∧
      ∀ (s : D.G) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^e • (((q : ℂ) • D.projectedPoincare s) φ))
          ∈ integralForms ι := by
  intro S K f
  obtain ⟨e, he, hmem, hmin, hclear⟩ :=
    D.m48_marked_physical_depth ι hp hΛ vq 1 φ hφ
  refine ⟨e, he, hmem, hmin, ?_⟩
  intro s ϑ hQ
  let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
  let fs := (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)
  have h0 : (p : embValRing)^e • φ ∈ N.comap f := by
    change f ((p : embValRing)^e • φ) ∈ N
    rw [map_smul]
    exact hclear ϑ hQ
  have hs : (p : embValRing)^e • φ ∈ N.comap fs := by
    rw [D.m48_physical_source_preimage_eq ι q ϑ s]
    exact h0
  change fs ((p : embValRing)^e • φ) ∈ N at hs
  rw [map_smul] at hs
  exact hs

/-- Source-to-physical filtration inclusion for the actual joint translate
map. Its sum kernel is kept intact, including cancellation between distinct
translates. This covers the empty translate set and imposes no independence
or finite-generation assumption on the source tuple. -/
theorem m48_marked_sum_filtration_le {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (t : Finset D.G) :
    let S : Submodule embValRing D.Column :=
      Data.integralColumns.map ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
        (p : embValRing)^D.jetCeil p • Data.integralColumns
    let K := S.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let F : (t → D.ramifiedColumns) →ₗ[embValRing] D.rows :=
      ∑ s : t, (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing).comp
        (LinearMap.proj s)
    let Ksum : Submodule embValRing (t → D.ramifiedColumns) :=
      Submodule.pi Set.univ (fun _ : t => K)
    ∀ (e : ℕ) (x : t → D.ramifiedColumns),
      (p : embValRing)^e • x ∈ Ksum ⊔ F.ker →
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^e • F x) ∈ integralForms ι := by
  intro S K F Ksum e x hx ϑ hQ
  let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
  have hK : Ksum ≤ N.comap F := by
    intro z hz
    have hz' (s : t) : z s ∈ K := (Submodule.mem_pi.mp hz) s (Set.mem_univ s)
    change D.Θ ϑ (F z) ∈ integralForms ι
    have hFz : F z = ∑ s : t, ((q : ℂ) • D.projectedPoincare s) (z s) := by
      simp [F]
    rw [hFz, map_sum]
    exact sum_mem fun s _ => D.m48_marked_physical_integral ι hp hΛ vq ϑ hQ s (hz' s)
  have hker : F.ker ≤ N.comap F := by
    intro z hz
    change F z ∈ N
    rw [LinearMap.mem_ker.mp hz]
    exact N.zero_mem
  have h := (sup_le hK hker) hx
  change F ((p : embValRing)^e • x) ∈ N at h
  rw [map_smul] at h
  exact h

end Data
