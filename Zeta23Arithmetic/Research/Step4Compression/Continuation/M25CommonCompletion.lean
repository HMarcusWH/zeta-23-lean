/-
M25 source candidate, uncompiled. Basis extension and period-cost source
adapted from Alpöge / Claude / Anthropic, upstream lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
No invocation of the old crude_rows, heightLe_volume_rows or long proof.
The actual period-generator span is explicit. The complement chosen here
is shared by the quotient and derived full-defect construction.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25SchurPrice
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25ScalePrice
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M17SourceJoinCandidates
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M22DefectCompletionCandidate

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- Uniform local and archimedean completion, with the original scale
bound and the new exact-prefix Schur-price receiver. Even n=0 or k=0 is
allowed. The source span premise is not hidden in the conclusion. -/
theorem m25_common_quotient_of_period_generators
    (P : Parameters) (D : Data P) (n : ℕ) (y : Fin n → D.rows) (V δ : ℝ)
    (hgen : PeriodGeneratorSpan D) (hi : LinearIndependent ℂ y)
    (hI : D.IndexLe y δ) (hy : ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp V) :
    ∃ (k : ℕ) (Q g : ℝ), D.rowDim=n+k ∧
      FullQuotientCompletion D n k y V δ Q g ∧ Q+(k:ℝ)*g≤(k:ℝ)*(D.b^3/4) := by
  classical
  obtain ⟨c,hc,s⟩ := hgen
  choose k z hz hiz hdim using exists_extend_basis_of_span_eq_top hi
    ((s ▸ span_image (D.goodProjTranslate 1)).trans
      (by simp [range_smul,NeZero.ne,Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using hz
  obtain ⟨θ,hfit⟩ := exists_isFitFamily D
  let β : ℝ := D.x^99+D.x₁^2*D.b^2
  let g : ℝ := ((2*D.m*D.m : ℕ):ℝ)*(2*(D.t:ℝ)*D.x^999)
  let Q : ℝ := (k:ℝ)*β
  let γ : PrimePadicIso → ℂ := fun ι => (c (θ ι)/c 1:ℂ)
  have hβ : ∀ σ a,(D.Θ 1 (z a)).normSqAt σ≤exp β := by
    intro σ a
    exact ez a ▸ Data.normSqAt_goodProjTranslate_le ((hψ a).2 σ)
  have hγ0 : ∀ ι,γ ι≠0 := by intro ι; dsimp [γ]; simp
  have hγ : HeightLe g (fun ι=>(‖γ ι‖^2:)⁻¹) := by
    simpa [γ,g] using hc θ hfit
  have hlocal : ∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]) (a : Fin k),
      γ ι • D.Θ (θ ι) (z a) ∈ integralForms ⟨j⟩ := by
    intro ι j a
    exact ez a ▸ Data.goodProjTranslate_mem_integralForms ⟨j⟩
      ((hψ a).1 _ _ ⟨j⟩ (hfit.1 ι)) 1
  have hQ := m25_schur_price_of_complement_norms P D n k y z β hβ
  have hprice0 : β+g≤D.b^3/4 := by
    dsimp [β,g]
    have h := m25_data_generator_price P D
    exact h.trans (by linarith [show 0≤D.b^3 by positivity])
  have hprice := mul_le_mul_of_nonneg_left hprice0 (show 0≤(k:ℝ) by positivity)
  refine ⟨k,Q,g,hdim,quotient_completion_of_integral_complement P D n k y z V δ Q g
    θ γ hiz hdim hfit hI hy hQ hγ0 hγ hlocal,?_⟩
  dsimp [Q]
  linarith only [hprice]

/-- Produce the defect price from the very quotient proof, not another
independently chosen basis, scalar, family of twists or index sequence. -/
theorem m25_defect_of_paid_quotient
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ)
    (h : FullQuotientCompletion D n k y V δ Q g)
    (hp : Q+(k:ℝ)*g≤(k:ℝ)*(D.b^3/4)) :
    FullDefectCompletion D n k y V δ (D.b^3/4) 0 :=
  defect_completion_of_common_quotient P D n k y V δ Q g (D.b^3/4) 0 h
    (by simpa using hp)

/-- Paired height cancellation with all actual witnesses present. -/
theorem m25_lower_of_common_quotient
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ)
    (h : FullQuotientCompletion D n k y V δ Q g) :
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+Q+k*g := by
  have hl := lower_of_height_receipt D V δ (Q+k*g)
    (full_quotient_height_receipt P D n k y V δ Q g h)
  linarith only [hl]


/-- The literal exact old long interface, with no positive dimension added,
now follows from the same common quotient proof on an arbitrary prefix. -/
theorem m25_exact_long_of_period_generators
    (P : Parameters) (D : Data P) (hgen : PeriodGeneratorSpan D) : ExactLong D := by
  intro n y δ V hi hnear hI hy
  obtain ⟨k,Q,g,hdim,hfull,hprice⟩ :=
    m25_common_quotient_of_period_generators P D n y V δ hgen hi hI hy
  have hlow := m25_lower_of_common_quotient P D n k y V δ Q g hfull
  have hdim' : (D.rowDim:ℝ)=n+k := by exact_mod_cast hdim
  have hb : 0<D.b := Data.HasLogBound.pos D
  have hk : (k:ℝ)≤4/D.b^2*D.rowDim := by nlinarith only [hnear,hdim']
  have hpaid := mul_le_mul_of_nonneg_right hk (show 0≤D.b^3/4 by positivity)
  have heq : (4/D.b^2*D.rowDim)*(D.b^3/4)=D.rowDim*D.b := by
    field_simp [hb.ne']; <;> ring
  rw [heq] at hpaid
  have hbL : D.b≤D.logB*D.budget := D.le_of_hasLogBound
  have hbpaid := mul_le_mul_of_nonneg_left hbL (show 0≤(D.rowDim:ℝ) by positivity)
  linarith only [hlow,hprice,hpaid,hbpaid]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
