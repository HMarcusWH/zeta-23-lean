import Zeta23Arithmetic.Research.Step4Compression.Continuation.M42TraceTests

/-! M47: convert the actual M42 trace bound into a greedy quotient-rank
bound. No Rallis metric, diagonalization of the mean, or M24 preimage
inequality is needed for this implication. Adapted from the M47 archive
(SHA-256 abc84d77bac5741f8289c3501e6d4db0f05f2b285c467c42460b405fdc45ab22).
The actual normalized trace remains a hypothesis. -/
noncomputable section
open Module Finset Fintype LinearMap Submodule OrthonormalBasis Complex Real
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {W I : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Fintype I] [Nonempty I]

/-- The trace tested on F-perp cannot exceed the dimension gained by
adding R to F. Intersections are charged exactly, not estimated by the
ambient dimension of R. -/
theorem m47_quotient_test_bound (F R : Submodule ℂ W) :
    ∑ j : Fin (finrank ℂ Fᗮ), ‖R.starProjection (stdOrthonormalBasis ℂ Fᗮ j : W)‖^2 ≤
      (finrank ℂ ↥(F⊔R):ℝ)-finrank ℂ F := by
  classical
  let q := stdOrthonormalBasis ℂ Fᗮ
  let z (j : Fin (finrank ℂ Fᗮ)) : W := q j
  let L := F⊓R
  have hz : Orthonormal ℂ z := q.orthonormal.comp_linearIsometry Fᗮ.subtypeₗᵢ
  have hzero (j : Fin (finrank ℂ Fᗮ)) : L.starProjection (z j)=0 := by
    apply L.eq_starProjection_of_mem_of_inner_eq_zero L.zero_mem
    intro w hw
    rw [sub_zero]
    exact (F.mem_orthogonal' (z j)).mp (q j).2 w hw.1
  have h := m42_nested_test_charge R L (show L≤R from inf_le_right) z hz
  simp only [hzero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,zero_add] at h
  have hd : (finrank ℂ ↥(F⊔R):ℝ)+finrank ℂ L=finrank ℂ F+finrank ℂ R := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq F R
  change (∑ j,‖R.starProjection (z j)‖^2)≤_
  linarith only [h,hd]

/-- Exact averaging over all translates yields a gain on the same
selected span. No rounded dimension target is introduced. -/
theorem m47_gain_from_trace (R : I → Submodule ℂ W) (c e : ℝ)
    (htrace : ∀ (n : ℕ) (z : Fin n → W), Orthonormal ℂ z →
      (c/finrank ℂ W)*((n:ℝ)-Real.sqrt (19*e*finrank ℂ W*n)-
        (1001/1000:ℝ)*e*finrank ℂ W)≤
      (∑ s : I,∑ j,‖(R s).starProjection (z j)‖^2)/(Fintype.card I:ℝ))
    (F : Submodule ℂ W) :
    ∃ s : I, (c/finrank ℂ W)*((finrank ℂ W:ℝ)-finrank ℂ F-
      Real.sqrt (19*e*finrank ℂ W*((finrank ℂ W:ℝ)-finrank ℂ F))-
      (1001/1000:ℝ)*e*finrank ℂ W)≤
        (finrank ℂ ↥(F⊔R s):ℝ)-finrank ℂ F := by
  classical
  let n := finrank ℂ Fᗮ
  let q := stdOrthonormalBasis ℂ Fᗮ
  let z (j : Fin n) : W := q j
  have hz : Orthonormal ℂ z := q.orthonormal.comp_linearIsometry Fᗮ.subtypeₗᵢ
  have hd : (finrank ℂ F:ℝ)+n=finrank ℂ W := by
    exact_mod_cast Submodule.finrank_add_finrank_orthogonal F
  have hn : (n:ℝ)=(finrank ℂ W:ℝ)-finrank ℂ F := by linarith only [hd]
  let gain (s : I) := (finrank ℂ ↥(F⊔R s):ℝ)-finrank ℂ F
  let a := (c/finrank ℂ W)*((n:ℝ)-Real.sqrt (19*e*finrank ℂ W*n)-
    (1001/1000:ℝ)*e*finrank ℂ W)
  have hcard : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have htest (s : I) : ∑ j,‖(R s).starProjection (z j)‖^2≤gain s :=
    m47_quotient_test_bound F (R s)
  have hmean : a≤(∑ s : I,gain s)/(Fintype.card I:ℝ) :=
    (htrace n z hz).trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun s (_ : s∈univ) => htest s)) hcard.le)
  have hex : ∃ s : I,a≤gain s := by
    by_contra! h
    have H := Finset.sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset I).Nonempty)
      (fun s (_ : s∈univ)=>h s)
    have H' : (∑ s : I,gain s)<(Fintype.card I:ℝ)*a := by simpa using H
    have H'' := (le_div_iff₀ hcard).mp hmean
    linarith only [H',H'']
  obtain ⟨s,hs⟩ := hex
  refine ⟨s,?_⟩
  dsimp only [a,gain] at hs
  rw [hn] at hs
  exact hs

/-- The one-charge trace leaves a slightly better defect than the M23
103 target. This statement remains conditional on the trace. -/
theorem m47_paid_gain102 (c d t e x : ℝ) (hc : 0<c) (hd : 0<d)
    (ht : 0≤t) (he : 0≤e)
    (hx : (c/d)*(t-Real.sqrt (19*e*d*t)-(1001/1000:ℝ)*e*d)≤x) :
    (19/20:ℝ)*(c/d)*(t-102*e*d)≤x := by
  have hroot : Real.sqrt (19*e*d*t)≤t/20+95*e*d := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [sq_nonneg (t/20-95*e*d)]
  have hp : (19/20:ℝ)*(t-102*e*d)≤t-Real.sqrt (19*e*d*t)-(1001/1000:ℝ)*e*d := by
    nlinarith only [hroot,mul_nonneg he hd.le]
  calc
    _ = (c/d)*((19/20:ℝ)*(t-102*e*d)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (div_nonneg hc.le hd.le)).trans hx

end Zeta23Arithmetic.Research.Step4Compression.Continuation
