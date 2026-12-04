import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42FrameCharge
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42TraceTests
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24DyadGeometry

/-!
Normalized-frame trace estimate from section 3 of the M42 archive,
SHA-256 53f664fe4f256c88bda8fbd47e5f4bcbe644ef7f706fed7c2271ecfe3bcad9f4.
Uses the retained Alpöge / Claude / Anthropic tensor dyad and pairing
identity through M24. The normalized input frame remains a premise.
-/

noncomputable section
open Module Finset Fintype LinearMap Submodule OrthonormalBasis Complex Real EuclideanSpace
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Actual normalized frame family: the averaged trace estimate holds for
EVERY orthonormal row test, and the Gram price is ec exactly once. -/
theorem m42_normalized_trace {ι I : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [Nonempty I]
    (P : I → EuclideanSpace ℂ ι →ₗ[ℂ] V) (W : Submodule ℂ V) (e : ℝ)
    (hc : 0<Fintype.card ι) (hd : 0<finrank ℂ W) (he : 0≤e)
    (hgram : ∀ s,∑ i,‖((P s).adjoint ∘ₗ P s-1) (.single i 1)‖≤e*Fintype.card ι)
    (hbad : ∀ s,∑ i,‖Wᗮ.orthogonalProjectionOnto (P s (.single i 1))‖^2≤4*e*Fintype.card ι)
    (henergy : ‖((Fintype.card I:ℝ)⁻¹) • ∑ s,
      dyadSum (stdOrthonormalBasis ℂ V) (fun i=>P s (.single i 1))‖^2≤
        (1+9*e)*(Fintype.card ι:ℝ)^2/finrank ℂ W) :
    ∀ (n : ℕ) (z : Fin n → W), Orthonormal ℂ z →
      ((Fintype.card ι:ℝ)/finrank ℂ W)*((n:ℝ)-
        Real.sqrt (19*e*finrank ℂ W*n)-e*finrank ℂ W)≤
      (∑ s : I, ∑ j, ‖(W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s).range.starProjection (z j)‖^2)/
        (Fintype.card I:ℝ) := by
  classical
  let c : ℝ := Fintype.card ι
  let d : ℝ := finrank ℂ W
  let b := stdOrthonormalBasis ℂ V
  let u (s : I) := dyadSum b (fun i=>P s (.single i 1))
  let U := ((Fintype.card I:ℝ)⁻¹) • ∑ s,u s
  let A := dyadSum b (fun i=>(stdOrthonormalBasis ℂ W i:V))
  have hc0 : 0<c := by dsimp [c]; exact_mod_cast hc
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast hd
  have hcard : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hA : ‖A‖^2=d := by
    rw [@norm_sq_eq_re_inner ℂ]
    exact m24_nested_dyads W W le_rfl
  have hgood (s : I) : (1-5*e)*c≤(⟪u s,A⟫_ℂ).re := by
    have htotal := (m24_frame_total (P s) (e*c) (hgram s)).1
    have hsplit : (⟪u s,A⟫_ℂ).re+∑ i,‖Wᗮ.orthogonalProjectionOnto (P s (.single i 1))‖^2=
        ∑ i,‖P s (.single i 1)‖^2 := by
      rw [m24_dyad_projection_mass,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _=>(norm_sq_eq_add_norm_sq_projection _ W).symm
    linarith only [htotal,hsplit,hbad s]
  have havg (Y : _) : (⟪U,Y⟫_ℂ).re=(∑ s,(⟪u s,Y⟫_ℂ).re)/(Fintype.card I:ℝ) := by
    change (⟪((Fintype.card I : ℝ)⁻¹) • (∑ s, u s), Y⟫_ℂ).re = _
    calc
      _ = (((Fintype.card I : ℝ)⁻¹) • ⟪∑ s, u s, Y⟫_ℂ).re := by
        exact congrArg Complex.re (inner_smul_left_eq_smul (𝕜 := ℂ) (∑ s, u s) Y ((Fintype.card I : ℝ)⁻¹))
      _ = _ := by
        rw [sum_inner]
        simp [Complex.smul_re, Complex.re_sum, div_eq_mul_inv, mul_comm]
  have hUA : (1-5*e)*c≤(⟪U,A⟫_ℂ).re := by
    rw [havg]
    apply (le_div_iff₀ hcard).mpr
    simpa [mul_comm] using Finset.sum_le_sum (fun s (_ : s∈univ)=>hgood s)
  intro n z hz
  let J := dyadSum b (fun j=>(z j:V))
  have hJ : ‖J‖^2=(n:ℝ) := by
    rw [@norm_sq_eq_re_inner ℂ,inner_dyadSum]
    simp only [← Submodule.coe_inner]
    change ((↑(∑ x : Fin n, ∑ y : Fin n, ‖⟪z y, z x⟫_ℂ‖ ^ 2) : ℂ)).re = _
    rw [Complex.ofReal_re]
    calc
      _ = ∑ x : Fin n, ∑ y : Fin n, if y = x then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        rw [orthonormal_iff_ite.mp hz y x]
        split_ifs <;> simp
      _ = _ := by simp
  have hAJ : (⟪A,J⟫_ℂ).re=(n:ℝ) := by
    rw [inner_dyadSum]
    simp only [map_sum,Complex.ofReal_re,←Submodule.coe_inner]
    rw [Finset.sum_comm]
    simp only [OrthonormalBasis.sum_sq_norm_inner_left,hz.1,one_pow]
    simp
  have hcen := m42_centered_test U A J c d n e hc0 hd0 (by positivity) he hA hJ hAJ henergy hUA
  have htest (s : I) : (⟪u s,J⟫_ℂ).re≤
      (∑ j,‖(W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s).range.starProjection (z j)‖^2)+e*c := by
    let B := W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s
    have hB (x) : ‖B x‖≤‖P s x‖ := W.norm_orthogonalProjectionOnto_apply_le _
    have h := m42_projector_excess (P s) B hB (EuclideanSpace.basisFun ι ℂ) z hz
    have heq : (⟪u s,J⟫_ℂ).re=∑ j,‖B.adjoint (z j)‖^2 := by
      rw [inner_dyadSum]
      simp only [map_sum,Complex.ofReal_re]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←(EuclideanSpace.basisFun ι ℂ).sum_sq_norm_inner_left]
      simp only [EuclideanSpace.basisFun_apply,LinearMap.adjoint_inner_left,B,
        LinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun x : ℂ => ‖x‖ ^ 2)
        (W.inner_orthogonalProjectionOnto_eq_of_mem_left (z j) (P s (.single i 1))).symm
    rw [heq]
    refine h.trans ?_
    exact add_le_add_right (by simpa only [EuclideanSpace.basisFun_apply] using hgram s) _
  rw [havg] at hcen
  have hsum := Finset.sum_le_sum (fun s (_ : s∈univ)=>htest s)
  rw [Finset.sum_add_distrib] at hsum
  have hmean := div_le_div_of_nonneg_right hsum hcard.le
  have hprice : ((∑ s : I,∑ j,‖(W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s).range.starProjection (z j)‖^2)+
      (∑ s : I,e*c))/(Fintype.card I:ℝ)=
      (∑ s : I,∑ j,‖(W.orthogonalProjectionOnto.toLinearMap ∘ₗ P s).range.starProjection (z j)‖^2)/
        (Fintype.card I:ℝ)+e*c := by simp; field_simp [hcard.ne'] <;> ring
  rw [hprice] at hmean
  have hid : (c/d)*(n-Real.sqrt (19*e*d*n)-e*d)=(c/d)*(n-Real.sqrt (19*e*d*n))-e*c := by
    field_simp [hd0.ne'] <;> ring
  change (c/d)*(n-Real.sqrt (19*e*d*n)-e*d)≤_
  rw [hid]
  linarith only [hcen,hmean]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
