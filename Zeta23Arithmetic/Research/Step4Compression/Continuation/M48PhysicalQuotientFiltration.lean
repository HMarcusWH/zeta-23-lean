import Zeta23.Step4Compression.Common.QuotientImageFiltration
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer

/-! R3-02: the physical quotient of a joint family of actual translates.

The arithmetic integrality input is the R2 marked-gauge transfer. It retains
Alpöge / Claude / Anthropic attribution, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.

The new map is the sum of the actual translated maps on a finite product of
ramified columns. Its kernel includes cancellations between different
translates. No equality of the individual translated kernels is assumed.
The filtered-image equality concerns valuation-ring modules, not residue-
field dimensions. No source dimension is replaced by physical rank.
-/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace Data

/-- Joint physical transfer with exact kernel and filtered-image equality.

For `a = 1`, `b = 0`, the restricted map is onto the actual physical quotient
of the locally integral source image. For `a = p^k`, `b = p^(k+1)`, it is onto
the corresponding physical image layer. The source layer is an image inside
an ambient quotient, which is valid even when `K + ker F` is not contained in
the integral source. The chosen rational scale and the full joint map are
fixed before the allowed multifold twist is quantified.
-/
theorem m48_marked_family_quotient_filtration
    {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    {n : ℕ} (s : Fin n → D.G) :
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    let A : Submodule embValRing (Fin n → D.ramifiedColumns) :=
      Submodule.pi Set.univ (fun _ =>
        (Data.integralColumns (D := D)).comap
          (D.ramifiedColumns.subtype.restrictScalars embValRing))
    let K : Submodule embValRing (Fin n → D.ramifiedColumns) :=
      Submodule.pi Set.univ (fun _ =>
        (Data.integralColumns.map
            ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
          (p : embValRing)^D.jetCeil p • Data.integralColumns).comap
            (D.ramifiedColumns.subtype.restrictScalars embValRing))
    let F : (Fin n → D.ramifiedColumns) →ₗ[embValRing] D.rows :=
      ∑ i, (((q : ℂ) • D.projectedPoincare (s i)).restrictScalars embValRing).comp
        (LinearMap.proj i)
    ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
      let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
      (K ⊔ F.ker ≤ N.comap F) ∧
      ∀ a b : embValRing,
        let L := K ⊔ F.ker ⊔ b • A
        let T := N ⊔ b • A.map F
        ∃ g : ((Fin n → D.ramifiedColumns) ⧸ L) →ₗ[embValRing] (D.rows ⧸ T),
          (∀ x, g (L.mkQ x) = T.mkQ (F x)) ∧
          g.ker = (T.comap F).map L.mkQ ∧
          g.range = F.range.map T.mkQ ∧
          ((a • A).map L.mkQ).map g = (a • A.map F).map T.mkQ := by
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  dsimp only
  let A : Submodule embValRing (Fin n → D.ramifiedColumns) :=
    Submodule.pi Set.univ (fun _ =>
      (Data.integralColumns (D := D)).comap
        (D.ramifiedColumns.subtype.restrictScalars embValRing))
  let K : Submodule embValRing (Fin n → D.ramifiedColumns) :=
    Submodule.pi Set.univ (fun _ =>
      (Data.integralColumns.map
          ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
        (p : embValRing)^D.jetCeil p • Data.integralColumns).comap
          (D.ramifiedColumns.subtype.restrictScalars embValRing))
  let F : (Fin n → D.ramifiedColumns) →ₗ[embValRing] D.rows :=
    ∑ i, (((q : ℂ) • D.projectedPoincare (s i)).restrictScalars embValRing).comp
      (LinearMap.proj i)
  intro ϑ hQ
  let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
  have hK : K ≤ N.comap F := by
    intro φ hφ
    change D.Θ ϑ (F φ) ∈ integralForms ι
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.restrictScalars_apply, map_sum]
    exact Submodule.sum_mem _ (fun i _ =>
      D.m48_marked_physical_integral ι hp hΛ vq ϑ hQ (s i)
        (hφ i (Set.mem_univ i)))
  constructor
  · refine sup_le hK ?_
    intro φ hφ
    change F φ ∈ N
    rw [LinearMap.mem_ker.mp hφ]
    exact N.zero_mem
  · intro a b
    exact Zeta23.Step4Compression.Common.quotient_image_filtration A K N F hK a b

end Data
