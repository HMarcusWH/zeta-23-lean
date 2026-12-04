import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42FrameCharge
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42LowCount

/-!
Projection-average spectral bound from the M42 archive,
SHA-256 53f664fe4f256c88bda8fbd47e5f4bcbe644ef7f706fed7c2271ecfe3bcad9f4.
Keeps the averaged trace estimates on the given finite-dimensional Hilbert space.
-/

noncomputable section
open Module Finset Fintype LinearMap Submodule OrthonormalBasis Complex Real
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {W I : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Fintype I]

def m42Average (R : I → Submodule ℂ W) : End ℂ W :=
  ((Fintype.card I:ℂ)⁻¹) • ∑ s : I,(R s).starProjection.toLinearMap

/-- The actual mean is symmetric in the given Hilbert metric. -/
theorem m42_average_symmetric (R : I → Submodule ℂ W) : (m42Average R).IsSymmetric := by
  intro x y
  have hscalar : (starRingEnd ℂ) ((Fintype.card I : ℂ)⁻¹) = (Fintype.card I : ℂ)⁻¹ := by
    rw [map_inv₀, map_natCast]
  simp only [m42Average, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left,
    inner_smul_right, inner_sum, sum_inner, hscalar]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  exact (R s).inner_starProjection_left_eq_right x y

/-- The quadratic form of the mean is the actual average projection energy. -/
theorem m42_average_energy (R : I → Submodule ℂ W) (x : W) :
    (⟪x,m42Average R x⟫_ℂ).re=(∑ s : I,‖(R s).starProjection x‖^2)/(Fintype.card I:ℝ) := by
  have hs (s : I) : (⟪x, (R s).starProjection x⟫_ℂ).re = ‖(R s).starProjection x‖ ^ 2 := by
    change RCLike.re ⟪x, (R s).starProjection x⟫_ℂ = _
    rw [inner_re_symm]
    exact (R s).re_inner_starProjection_eq_normSq x
  simp only [m42Average, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  change (Fintype.card I : ℝ)⁻¹ * (∑ s : I, (⟪x, (R s).starProjection x⟫_ℂ).re) = _
  rw [Finset.sum_congr rfl (fun s _ => hs s), div_eq_mul_inv, mul_comm]

variable [Nonempty I]

/-- The actual Hilbert spectral high space from all finite orthonormal
trace tests. No choice of a nonisometric coordinate map. -/
theorem m42_half_from_trace (R : I → Submodule ℂ W) (c e : ℝ)
    (hc : 0<c) (hd : 0<finrank ℂ W) (he : 0≤e)
    (htrace : ∀ (n : ℕ) (z : Fin n → W), Orthonormal ℂ z →
      (c/finrank ℂ W)*((n:ℝ)-Real.sqrt (19*e*finrank ℂ W*n)-
        (1001/1000:ℝ)*e*finrank ℂ W)≤
      (∑ s : I,∑ j,‖(R s).starProjection (z j)‖^2)/(Fintype.card I:ℝ)) :
    ∃ H : Submodule ℂ W, (1-80*e)*(finrank ℂ W:ℝ)≤finrank ℂ H ∧
      ∀ x : W, (c/(2*finrank ℂ W))*‖H.starProjection x‖^2≤
        (∑ s : I,‖(R s).starProjection x‖^2)/(Fintype.card I:ℝ) := by
  classical
  let d := finrank ℂ W
  let mu : ℝ := c/(2*d)
  let T := m42Average R
  have hT : T.IsSymmetric := m42_average_symmetric R
  let f := hT.eigenvectorBasis (n:=d) rfl
  let a := hT.eigenvalues (n:=d) rfl
  have hd0 : 0<(d:ℝ) := by dsimp [d]; exact_mod_cast hd
  have hmu : 0<mu := by dsimp [mu]; positivity
  have hdiag (i : Fin d) : (∑ s : I,‖(R s).starProjection (f i)‖^2)/(Fintype.card I:ℝ)=a i := by
    rw [←m42_average_energy R]
    change (⟪f i,T (f i)⟫_ℂ).re=_
    have hev : T (f i) = (a i : ℂ) • f i := hT.apply_eigenvectorBasis rfl i
    rw [hev, inner_smul_right, Complex.re_ofReal_mul]
    have hself : (⟪f i, f i⟫_ℂ).re = 1 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm.trans (by simp [f.orthonormal.1])
    rw [hself, mul_one]
  have hnon (i : Fin d) : 0≤a i := by rw [←hdiag]; positivity
  let low := (univ : Finset (Fin d)).filter (fun i=>a i<mu)
  let high := (univ : Finset (Fin d)).filter (fun i=>mu≤a i)
  let k := low.card
  let ek : Fin k ≃ low := (Fintype.equivFinOfCardEq (Fintype.card_coe low)).symm
  let z (j : Fin k) := f (ek j)
  have hz : Orthonormal ℂ z := f.orthonormal.comp _ (Subtype.val_injective.comp ek.injective)
  have hlow (j : Fin k) : a (ek j)≤mu := (Finset.mem_filter.mp (ek j).2).2.le
  have hsum : (∑ s : I,∑ j,‖(R s).starProjection (z j)‖^2)/(Fintype.card I:ℝ)≤mu*k := by
    rw [Finset.sum_comm,Finset.sum_div]
    calc
      _ = ∑ j,a (ek j) := Finset.sum_congr rfl fun j _=>hdiag (ek j)
      _ ≤ ∑ j : Fin k,mu := Finset.sum_le_sum fun j _=>hlow j
      _ = _ := by simp [mul_comm]
  have hbad := (htrace k z hz).trans hsum
  have hbad' : (c/(d:ℝ))*((k:ℝ)-Real.sqrt (19*e*d*k)-(1001/1000:ℝ)*e*d)≤(c/d)*((k:ℝ)/2) := by
    convert hbad using 1
    dsimp [mu]; ring
  have h80 := m42_low_count80 c d e k hc hd0 he (by positivity) hbad'
  let H : Submodule ℂ W := span ℂ ((high.image f : Finset W):Set W)
  let v := OrthonormalBasis.span f.orthonormal high
  have hdim : finrank ℂ H=high.card := by
    rw [finrank_eq_card_basis v.toBasis,Fintype.card_coe]
  have hparts : low.card+high.card=d := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
      (p := fun i=>a i<mu)
    simpa [low,high,not_lt] using h
  have hparts' : (k:ℝ)+finrank ℂ H=d := by rw [hdim]; exact_mod_cast hparts
  refine ⟨H,by nlinarith only [h80,hparts'],?_⟩
  intro x
  have hp : ‖H.starProjection x‖^2=∑ i∈high,‖⟪f i,x⟫_ℂ‖^2 := by
    change ‖H.orthogonalProjectionOnto x‖ ^ 2 = _
    rw [← v.sum_sq_norm_inner_right (H.orthogonalProjectionOnto x)]
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    have hv : (v i : W) = f i := OrthonormalBasis.span_apply f.orthonormal high i
    rw [hv]
  rw [←m42_average_energy R,m42_spectral_energy T hT,hp,Finset.mul_sum]
  calc
    _ ≤ ∑ i∈high,a i*‖⟪f i,x⟫_ℂ‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _=>mul_nonneg (hnon i) (sq_nonneg _))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
