import Zeta23Arithmetic.Research.Step4Compression.S4Q.CommonPrefixQuotientData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.RelativePeriodCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49QuotientReceipt

/-!
Common-period and common-fit handoff for literal prefixes.

The relative-span hypothesis is explicit. The construction uses the
credited M49 integral generators and determinant/height receivers; it does
not establish independence of that arithmetic foundation. No supplier,
star bound or terminal is used as a proof input.

Retained arithmetic attribution: Alpöge / Claude / Anthropic,
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0, through the existing M49 source modules.

A single fitted family is chosen before all prefixes. The scalar gamma
is common to those prefixes and to every conjugate and local test of
each completed basis. Source candidate against PR #333 head
35de178dbbca5700ec884f368ec7849075a296fe; pinned replay is pending.
-/

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters Data Space
open LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.S4Q
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common

variable {P : Parameters} {D : Data P}
variable {c : D.MFoldTwist → ℂˣ} {θ : PrimePadicIso → D.MFoldTwist}
variable {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}

/-- The generator and prefix-index tests quantify over every twist.
Replacing the fit preserves the actual basis, period, generators,
index-loss sequence and every original test. -/
theorem fixed_prefix_receipt_of_relative_span
    (D : Data P) (c : D.MFoldTwist → ℂˣ)
    (θ : PrimePadicIso → D.MFoldTwist) (hfit : D.IsFitFamily θ)
    (y : Fin n → D.rows) (V δ : ℝ)
    (hi : LinearIndependent ℂ y) (hI : D.IndexLe y δ)
    (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)
    (hc : D.CostsSquares (2 * D.m * D.m) (c ·))
    (hspan : span ℂ (Set.range y ∪
      D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) = ⊤) :
    Nonempty (CommonPrefixQuotientReceipt D c θ n y V δ) := by
  obtain ⟨w, hw⟩ :=
    fixedCompletion_of_relative_span D y V δ hi hI hy c hc hspan
  let w' : M49FixedCompletion D n y V δ :=
    { w with θ := θ, fit := hfit }
  exact ⟨⟨w', hw, rfl⟩⟩

/-- One fitted family is chosen before every prefix. The period is fixed
in the common relative-span premise. -/
theorem common_prefix_receipts_of_relative_spans
    (D : Data P) (c : D.MFoldTwist → ℂˣ)
    (hc : D.CostsSquares (2 * D.m * D.m) (c ·))
    (hspan : ∀ {n : ℕ} (y : Fin n → D.rows),
      span ℂ (Set.range y ∪
        D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) = ⊤) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsFitFamily θ ∧
      ∀ {n : ℕ} (y : Fin n → D.rows) (V δ : ℝ),
        LinearIndependent ℂ y → D.IndexLe y δ →
        (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
        Nonempty (CommonPrefixQuotientReceipt D c θ n y V δ) := by
  obtain ⟨θ, hfit⟩ := exists_isFitFamily D
  refine ⟨θ, hfit, ?_⟩
  intro n y V δ hi hI hy
  exact fixed_prefix_receipt_of_relative_span
    D c θ hfit y V δ hi hI hy hc (hspan y)

namespace CommonPrefixQuotientReceipt

variable (r : CommonPrefixQuotientReceipt D c θ n y V δ)

/-- Equality of scalar functions, not separate choices at each place. -/
theorem gamma_eq :
    m49Gamma D r.completion.period r.completion.θ = m49Gamma D c θ := by
  rw [r.period_eq, r.fit_eq]

/-- Exact original S34/Q07 completion type from the literal completion. -/
theorem quotient :
    FullQuotientCompletion D n r.completion.k y V δ
      (m49Q D r.completion.k) (m49G D) :=
  m49_quotient_receipt r.completion

/-- Uniform full-covolume bound, including singular prefix Grams. -/
theorem full_covolume :
    ∀ σ, covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ r.completion.z)) σ ≤
      exp (V + m49Q D r.completion.k) :=
  m49_full_covolume r.completion

/-- The nonsingular quotient branch cancels the actual prefix determinant
at the tested conjugate. -/
theorem schur_price :
    ∀ σ,
      let F := pairingMatrix
        (D.Θ 1 ∘ (y ⊕ᵥ r.completion.z)) (fun _ => σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 →
        ‖(C - Bᴴ * A⁻¹ * B).det‖ ≤ exp (m49Q D r.completion.k) :=
  m49_schur_price r.completion

/-- Both local recombinations use the common gamma and retain the two
embeddings and twice the original index-loss charge. -/
theorem recombine_pair (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]) :
    let j' := j.comp (starRingEnd ℂ)
    ∃ M' M :
        Matrix (Fin n ⊕ Fin r.completion.k)
          (Fin n ⊕ Fin r.completion.k) ℂ,
      (∀ i,
        ∑ l, M' i l • D.Θ (θ ι) ((y ⊕ᵥ r.completion.z) l) ∈
          m49Lattice D θ ι j') ∧
      (∀ i,
        ∑ l, M i l • D.Θ (θ ι) ((y ⊕ᵥ r.completion.z) l) ∈
          m49Lattice D θ ι j) ∧
      exp (-2 * r.completion.e ι.1) *
          ‖j' (m49Gamma D c θ ι)‖ ^ r.completion.k *
          ‖j (m49Gamma D c θ ι)‖ ^ r.completion.k ≤
        ‖j' M'.det‖ * ‖j M.det‖ := by
  simpa only [r.period_eq, r.fit_eq] using
    m49_recombine_pair r.completion ι j

/-- Actual forward volume ratio on the preselected fitted family. -/
theorem forward_height :
    HeightLe
      (V + 2 * δ + m49Q D r.completion.k +
        (r.completion.k : ℝ) * m49G D)
      (fun ι => D.𝔷 (θ ι) / D.𝔷 1) := by
  simpa only [r.fit_eq] using m49_forward_height r.completion

/-- Construct the typed S34 height receipt on the original common theta.
The retained reciprocal-height and determinant arithmetic remain
dependencies, and no new fitting family is chosen. -/
theorem height_receipt :
    HeightReceipt D V δ
      (m49Q D r.completion.k + r.completion.k * m49G D) := by
  have hfit : D.IsFitFamily θ := r.fit_eq ▸ r.completion.fit
  have hvol : ∀ ι, D.𝔷 (θ ι) ≠ 0 := by
    simpa only [r.fit_eq] using (m49_vol_nonzero r.completion).2
  refine ⟨θ, hfit, (m49_vol_nonzero r.completion).1, hvol,
    D.heightLe_volume_ratio_sq hfit, ?_⟩
  convert r.forward_height using 1 <;> ring

/-- The explicit M49 determinant and scalar cost of this completion. -/
theorem price :
    m49Q D r.completion.k + (r.completion.k : ℝ) * m49G D ≤
      (r.completion.k : ℝ) * (D.b ^ 3 / 8) :=
  m49_price_eighth r.completion

/-- A full prefix has an empty complement with the same period and fit. -/
theorem complement_eq_zero (hn : n = D.rowDim) :
    r.completion.k = 0 := by
  have hdim := r.completion.dim_eq
  omega

/-- The same construction permits an empty prefix. -/
theorem complement_eq_rowDim (hn : n = 0) :
    r.completion.k = D.rowDim := by
  have hdim := r.completion.dim_eq
  omega

end CommonPrefixQuotientReceipt
end Zeta23Arithmetic.Research.Step4Compression.S4Q
