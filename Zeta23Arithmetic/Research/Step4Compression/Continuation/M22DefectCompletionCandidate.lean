/-
PR333 M22, candidate source refactoring, not compiled.
Adaptation of explicit proof fragments from the retained Alpöge / Claude /
Anthropic source, Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
New/Exchange/CrudeRows.lean and New/Endgame/LongForms.lean at
94e116ce8c0976054a875e5806157b505629664b.
No claim of a new proof of the underlying grid/period arithmetic. The
full-defect path avoids the Schur-price join. The generator span premise
below is explicitly supplied by the M12 attributed coefficient construction;
it is not silently satisfied by importing Data.crude_rows.
-/
import Zeta23Arithmetic.Research.Step4Compression.S34.DefectCompletion

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters Data Space LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- Precisely the pre-projection common generator predicate. It is not a
new assumption of a terminal theorem: it must be derived from the actual
retained grid/period source before this candidate may be applied. -/
def PeriodGeneratorSpan (D : Data P) : Prop :=
  ∃ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2*D.m*D.m) (c ·) ∧
    span ℂ {y : D.principalForms (D.spaceY 0) |
      (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
        (c ϑ/c 1:ℂ) • D.iotaAtLevel ϑ y ∈ integralForms (l:=l) ι) ∧
      ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ (D.ι .one y).1 g) ≤
        exp (D.x₁^2*D.b^2)} = ⊤

/-- For an arbitrary prefix, construct a single actual full-defect receipt
from the normalized-period generator span. No Schur inverse, spectral
choice or near-spanning assumption enters this construction. The price
uses the original (permitted in this lane) source scale estimate. -/
theorem m22_full_defect_of_period_generators
    (P : Parameters) (D : Data P) (n : ℕ) (y : Fin n → D.rows) (V δ : ℝ)
    (hgen : PeriodGeneratorSpan D) (hi : LinearIndependent ℂ y)
    (hI : D.IndexLe y δ) (hy : ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp V) :
    ∃ k : ℕ, D.rowDim=n+k ∧ FullDefectCompletion D n k y V δ (D.b^3/4) 0 := by
  classical
  obtain ⟨c,hc,s⟩ := hgen
  obtain ⟨e,he,hindex⟩ := hI
  choose k z hz hiz hdim using exists_extend_basis_of_span_eq_top hi
    ((s ▸ span_image (D.goodProjTranslate 1)).trans
      (by simp [range_smul,NeZero.ne,Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using hz
  obtain ⟨θ,hfit⟩ := exists_isFitFamily D
  obtain ⟨cvol,hcvol,hvol⟩ := D.volume_iota_eq_prod_liftVolume
  let β : ℝ := D.x^99+D.x₁^2*D.b^2
  let g : ℝ := ((2*D.m*D.m : ℕ):ℝ)*(2*(D.t:ℝ)*D.x^999)
  let Q : ℝ := k*β
  let γ : PrimePadicIso → ℂ := fun ι => (c (θ ι)/c 1:ℂ)
  have hβ : ∀ σ a,(D.Θ 1 (z a)).normSqAt σ ≤ exp β := by
    intro σ a
    exact ez a ▸ normSqAt_goodProjTranslate_le ((hψ a).2 σ)
  have hfull : ∀ σ,covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ z)) σ≤exp (V+Q) := by
    intro σ
    rw [show D.Θ 1 ∘ (y ⊕ᵥ z)=(D.Θ 1 ∘ y) ⊕ᵥ (D.Θ 1 ∘ z) from
      (Sum.comp_elim ..)]
    exact covolumeSq_elim_le (hβ σ) (hy σ)
  have hprice0 : β+g≤D.b^3/4 := by
    dsimp [β,g]
    push_cast
    exact D.le_of_hasLogBound
  have hprice : Q+(k:ℝ)*g≤(k:ℝ)*(D.b^3/4)+0 := by
    have h := mul_le_mul_of_nonneg_left hprice0 (show 0≤(k:ℝ) by positivity)
    dsimp [Q]
    linarith only [h]
  refine ⟨k,hdim,z,θ,γ,e,Q,g,fun _ j=>(integralForms ⟨j⟩).carrier,
    (D.iotaAtLevel_injective 1).comp Subtype.val_injective,hiz,hdim,hfit,
    (hvol 1).1,fun ι=>(hvol (θ ι)).1,D.heightLe_volume_ratio_sq hfit,
    hy,hfull,hprice,?_,?_,he,?_,?_⟩
  · intro ι; dsimp [γ]; simp
  · simpa [γ,g] using hc θ hfit
  · intro ι j a ha b hb
    simpa using (norm_inner_le_one _ _ ⟨j⟩
      (fun x ↦ by erw [D.classAut_eq_bot_of_le_chosenLevel (Subgroup.map_mono fun _ h ↦
        funext fun _ ↦ (h (.inl _) ⟨⟩).2) (by bound [D.card_Y_le .refl])]) ha hb :)
  · intro ι j
    exact (hindex _ ⟨j⟩ _ (hfit.1 ι)).imp'
      ((algebraMap ..).mapMatrix · |>.fromBlocks 0 0 ((γ ι : ℂ) • 1))
      (fun _ ↦ .imp (by grw [·]; simp [← RingHom.map_det,-RingHom.mapMatrix_apply])
        (by simpa [γ,Matrix.one_apply] using! And.intro · fun a ↦ ez a ▸
          goodProjTranslate_mem_integralForms ⟨j⟩ ((hψ a).1 _ _ ⟨j⟩ (hfit.1 ι)) 1))

/-- Exact old long inequality via the new full-defect receipt. The only
remaining external premise in this candidate is the genuine period generator
span on the actual D; the original forward height/long theorem is not used.
The zero-row case is included by the division-free scalar argument. -/
theorem m22_exact_long_of_period_generators
    (P : Parameters) (D : Data P) (hgen : PeriodGeneratorSpan D) : ExactLong D := by
  intro n y δ V hi hnear hI hy
  obtain ⟨k,hdim,hcomp⟩ := m22_full_defect_of_period_generators P D n y V δ hgen hi hI hy
  have hheight := full_defect_height_receipt P D n k y V δ (D.b^3/4) 0 hcomp
  have hlow := lower_of_height_receipt D V δ ((k:ℝ)*(D.b^3/4)+0) hheight
  have hdim' : (D.rowDim:ℝ)=n+k := by exact_mod_cast hdim
  have hb : 0<D.b := HasLogBound.pos D
  have hk : (k:ℝ)≤4/D.b^2*D.rowDim := by nlinarith only [hnear,hdim']
  have hprice := mul_le_mul_of_nonneg_right hk (show 0≤D.b^3/4 by positivity)
  have hidentity : (4/D.b^2*D.rowDim)*(D.b^3/4)=D.rowDim*D.b := by
    field_simp [hb.ne'] <;> ring
  rw [hidentity] at hprice
  have hbL : D.b≤D.logB*D.budget := D.le_of_hasLogBound
  have hpaid := mul_le_mul_of_nonneg_left hbL (show 0≤(D.rowDim:ℝ) by positivity)
  linarith only [hlow,hprice,hpaid]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
