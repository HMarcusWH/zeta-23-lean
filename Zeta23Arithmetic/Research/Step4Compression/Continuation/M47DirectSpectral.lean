import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42SpectralHalf
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47HilbertCoordinates
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets

/-! M47: actual direct spectral witness in Petersson-orthonormal
coordinates. Uses the actual ramified range, not a surrogate c-column
matrix or the physical theta norm. No Rallis metric premise. Uncompiled. -/
noncomputable section
open Module Matrix Finset Fintype Submodule LinearMap OrthonormalBasis Real
open scoped InnerProductSpace Matrix BigOperators ComplexOrder Fint
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
variable {W C I : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [AddCommGroup C] [Module ℂ C]
  [Fintype I] [Nonempty I] {d c : ℕ}

/-- Use a genuine rectangular coordinate matrix of the ramifying map;
no isometry on the column coordinates is required. -/
theorem m47_rectangular_range (b : OrthonormalBasis (Fin d) ℂ W)
    (p : Basis (Fin c) ℂ C) (A : C →ₗ[ℂ] W) :
    LinearMap.range (A.toMatrix p b.toBasis).mulVecLin =
      A.range.map (m47Coord b).toLinearMap := by
  have h (x : C) : (A.toMatrix p b.toBasis).mulVecLin (p.equivFun x) =
      m47Coord b (A x) := by
    simpa [m47Coord,Module.Basis.equivFun_apply,Matrix.mulVecLin_apply] using
      LinearMap.toMatrix_mulVec_repr p b.toBasis A x
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := p.equivFun.surjective v
    rw [h]
    exact ⟨A x,⟨x,rfl⟩,rfl⟩
  · rintro ⟨z,⟨x,rfl⟩,rfl⟩
    exact ⟨p.equivFun x,h x⟩

/-- Nonnegative real energy plus symmetry gives the actual complex PSD
predicate, including the zero imaginary part. -/
theorem m47_matrix_psd_of_energy (b : OrthonormalBasis (Fin d) ℂ W)
    (A : End ℂ W) (hA : A.IsSymmetric) (hpos : ∀ x,0≤(⟪x,A x⟫_ℂ).re) :
    (m47Matrix b A).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (m47Matrix b A)ᴴ=m47Matrix b A
    rw [m47_matrix_adjoint,hA.adjoint_eq]
  · intro y
    obtain ⟨x,rfl⟩ := (m47Coord b).surjective y
    change 0≤∑ i,star (m47Coord b x i)*((m47Matrix b A).mulVecLin (m47Coord b x)) i
    rw [m47_matrix_action,m47_coord_inner]
    apply Complex.nonneg_iff.mpr
    refine ⟨hpos x,?_⟩
    have h := inner_im_symm (𝕜 := ℂ) x (A x)
    rw [hA x x] at h
    linarith only [h]

/-- The uniform coordinate average retains the actual group cardinal.
No unitary action is needed to form it. -/
theorem m47_matrix_average (b : OrthonormalBasis (Fin d) ℂ W)
    (R : I → Submodule ℂ W) :
    averageProjection (fun s=>m47Matrix b (R s).starProjection.toLinearMap)=
      m47Matrix b (m42Average R) := by
  simp [averageProjection,m42Average,m47Matrix,map_sum,map_smul,Complex.real_smul]

/-- Preserve the actual half-coverage inequality as the frozen quarter
PSD inequality. -/
theorem m47_matrix_coverage (b : OrthonormalBasis (Fin d) ℂ W)
    (R : I → Submodule ℂ W) (H : Submodule ℂ W) (μ : ℝ)
    (hE : ∀ x : W,μ*‖H.starProjection x‖^2≤
      (∑ s : I,‖(R s).starProjection x‖^2)/(Fintype.card I:ℝ)) :
    (averageProjection (fun s=>m47Matrix b (R s).starProjection.toLinearMap)-
      μ • m47Matrix b H.starProjection.toLinearMap).PosSemidef := by
  let A := m42Average R-(μ:ℂ) • H.starProjection.toLinearMap
  have hA : A.IsSymmetric := by
    intro x y
    simp only [A,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_smul_right,map_ofReal]
    rw [m42_average_symmetric R x y,H.inner_starProjection_left_eq_right]
  have hpos (x : W) : 0≤(⟪x,A x⟫_ℂ).re := by
    have hp : (⟪x,H.starProjection x⟫_ℂ).re=‖H.starProjection x‖^2 := by
      change RCLike.re ⟪x,H.starProjection x⟫_ℂ = _
      rw [inner_re_symm]
      exact H.re_inner_starProjection_eq_normSq x
    change 0≤(⟪x,m42Average R x-(μ:ℂ) • H.starProjection x⟫_ℂ).re
    rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,
      hp,m42_average_energy R]
    linarith only [hE x]
  rw [m47_matrix_average]
  have h := m47_matrix_psd_of_energy b A hA hpos
  have hs : m47Matrix b ((μ:ℂ) • H.starProjection.toLinearMap) =
      μ • m47Matrix b H.starProjection.toLinearMap := calc
    _ = (μ:ℂ) • m47Matrix b H.starProjection.toLinearMap :=
      map_smul (LinearMap.toMatrix b.toBasis b.toBasis) (μ:ℂ) _
    _ = _ := (RCLike.real_smul_eq_coe_smul (K := ℂ) μ _).symm
  have heq : m47Matrix b A =
      m47Matrix b (m42Average R) - μ • m47Matrix b H.starProjection.toLinearMap := calc
    _ = m47Matrix b (m42Average R) -
        m47Matrix b ((μ:ℂ) • H.starProjection.toLinearMap) :=
      map_sub (LinearMap.toMatrix b.toBasis b.toBasis) _ _
    _ = _ := by rw [hs]
  rw [heq] at h
  exact h

/-- Construct the rectangular and orthonormal coordinates on abstract
submodules, before instantiating the arithmetic row and column carriers.
Every range is still the actual ramified range supplied by the caller. -/
private theorem m47_direct_coordinate_receipt
    {V X J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup X] [Module ℂ X]
    [Fintype J] [Nonempty J]
    (W₀ : Submodule ℂ V) (C₀ : Submodule ℂ X)
    (R : J → Submodule ℂ W₀) (A : J → (↥C₀ →ₗ[ℂ] ↥W₀))
    (hrange : ∀ s, (A s).range = R s) (b₀ : ℝ)
    (half : 0 < finrank ℂ W₀ ∧ 0 < finrank ℂ C₀ ∧ 1000 ≤ b₀ ∧
      ∃ H : Submodule ℂ W₀, (1 - 80 / b₀^4) * (finrank ℂ W₀ : ℝ) ≤ finrank ℂ H ∧
        ∀ x : W₀, ((finrank ℂ C₀ : ℝ)/(2*finrank ℂ W₀))*‖H.starProjection x‖^2 ≤
          (∑ s : J,‖(R s).starProjection x‖^2)/(Fintype.card J:ℝ)) :
    ∃ (e : W₀ ≃ₗ[ℂ] (Fin (finrank ℂ W₀) → ℂ))
      (T : J → Matrix (Fin (finrank ℂ W₀)) (Fin (finrank ℂ C₀)) ℂ)
      (Q : J → Matrix (Fin (finrank ℂ W₀)) (Fin (finrank ℂ W₀)) ℂ)
      (H : Submodule ℂ (Fin (finrank ℂ W₀) → ℂ))
      (S : Matrix (Fin (finrank ℂ W₀)) (Fin (finrank ℂ W₀)) ℂ),
      0 < finrank ℂ W₀ ∧ 0 < finrank ℂ C₀ ∧ 1000 ≤ b₀ ∧
      (∀ s, LinearMap.range (T s).mulVecLin = (R s).map e.toLinearMap) ∧
      (∀ s, IsRangeProjection (Q s) (LinearMap.range (T s).mulVecLin)) ∧
      IsRangeProjection S H ∧
      (averageProjection Q - ((finrank ℂ C₀:ℝ)/(4*finrank ℂ W₀)) • S).PosSemidef ∧
      (1-2/b₀^2)*(finrank ℂ W₀:ℝ) ≤ finrank ℂ H := by
  obtain ⟨hd,hc,hb,H,hH,hE⟩ := half
  letI : FiniteDimensional ℂ (↥C₀) := FiniteDimensional.of_finrank_pos hc
  let b := stdOrthonormalBasis ℂ (↥W₀)
  let p := Module.finBasis ℂ (↥C₀)
  let T (s : J) := (A s).toMatrix p b.toBasis
  let Q (s : J) := m47Matrix b (R s).starProjection.toLinearMap
  let S := m47Matrix b H.starProjection.toLinearMap
  let μ : ℝ := (finrank ℂ C₀:ℝ)/(4*finrank ℂ W₀)
  have hR (s : J) : LinearMap.range (T s).mulVecLin=(R s).map (m47Coord b).toLinearMap := calc
    _ = (A s).range.map (m47Coord b).toLinearMap :=
      m47_rectangular_range b p (A s)
    _ = _ := congrArg (fun K : Submodule ℂ W₀ => K.map (m47Coord b).toLinearMap) (hrange s)
  have hQ (s : J) : IsRangeProjection (Q s) (LinearMap.range (T s).mulVecLin) := by
    rw [hR s]
    exact m47_matrix_projection b (R s)
  have hμ : μ≤(finrank ℂ C₀:ℝ)/(2*finrank ℂ W₀) := by
    have hd0 : 0<(finrank ℂ W₀:ℝ) := by exact_mod_cast hd
    dsimp [μ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hE' (x : W₀) : μ*‖H.starProjection x‖^2≤
      (∑ s : J,‖(R s).starProjection x‖^2)/(Fintype.card J:ℝ) :=
    (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans (hE x)
  have hcov := m47_matrix_coverage b R H μ hE'
  have hdim : finrank ℂ (H.map (m47Coord b).toLinearMap)=finrank ℂ H := by
    let f := (m47Coord b).toLinearMap.comp H.subtype
    have hi : Function.Injective f := (m47Coord b).injective.comp H.subtype_injective
    have hr : f.range=H.map (m47Coord b).toLinearMap := by simp [f,LinearMap.range_comp]
    exact (congrArg (fun K : Submodule ℂ (Fin (finrank ℂ W₀) → ℂ) => finrank ℂ ↥K)
      hr).symm.trans (LinearEquiv.ofInjective f hi).finrank_eq.symm
  have hb2 : (40:ℝ)≤b₀^2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 2
    norm_num at h
    linarith
  have hsmall : (80:ℝ)/b₀^4≤2/b₀^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right (show (80:ℝ)≤2*b₀^2 by linarith) (sq_nonneg b₀)
    nlinarith only [h]
  refine ⟨m47Coord b,T,Q,H.map (m47Coord b).toLinearMap,S,hd,hc,hb,hR,hQ,
    m47_matrix_projection b H,hcov,?_⟩
  rw [hdim]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) (by positivity)).trans hH

end Zeta23Arithmetic.Research.Step4Compression.Continuation

open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Data
variable {P} (D : Data P)

/-- The exact frozen direct spectral certificate, without the isotypic
covariance condition or physical theta metric. -/
lemma m47_direct_spectral_candidate : SourceSpectralCoverage D := by
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  let A (s : D.G) : ↥D.Column →ₗ[ℂ] ↥D.rows :=
    D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.ramifyingOp .univ
  exact m47_direct_coordinate_receipt D.rows D.Column
    (fun s : D.G => (D.projectedPoincare s).range) A
    (fun s => (m24_actual_ramified_range D s).symm) D.b D.m42_actual_half80_candidate
end Data

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
/-- Literal registered S3.10::direct target. -/
theorem m47_direct_spectral_supplier_candidate : data_projected_orbit_coverage_target := by
  intro P D
  exact D.m47_direct_spectral_candidate
end Zeta23Arithmetic.Research.Step4Compression.Continuation
