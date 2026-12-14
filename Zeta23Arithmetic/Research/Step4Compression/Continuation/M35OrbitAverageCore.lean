import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35OrbitAverageCoreDefs
import Mathlib.Tactic.Ring

/-! Finite orbit averages for a given unitary action, before specialization to physical rows. -/
noncomputable section
open Module Finset Submodule
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {G W : Type*} [Group G] [Fintype G] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

omit [Fintype G] in
/-- A unitary linear action transports orthogonal projections exactly. -/
theorem m35_projection_unitary_transport (rho : G →* End ℂ W)
    (hU : ∀ s x y,⟪rho s x,rho s y⟫_ℂ=⟪x,y⟫_ℂ)
    (R : Submodule ℂ W) (s : G) (x : W) :
    (R.map (rho s)).starProjection (rho s x)=rho s (R.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨R.starProjection x,R.starProjection_apply_mem _,rfl⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [←map_sub,hU]
    exact R.starProjection_inner_eq_zero x z hz

omit [Fintype G] in
/-- Group multiplication preserves the actual translated subspaces and
conjugates the orbit projectors. -/
theorem m35_orbit_proj_transport (rho : G →* End ℂ W)
    (hU : ∀ s x y,⟪rho s x,rho s y⟫_ℂ=⟪x,y⟫_ℂ)
    (R : Submodule ℂ W) (g s : G) (x : W) :
    m35OrbitProj rho R (g*s) (rho g x)=rho g (m35OrbitProj rho R s x) := by
  have hmap : (R.map (rho s)).map (rho g)=R.map (rho (g*s)) := by
    rw [← Submodule.map_comp, map_mul]
    rfl
  simpa only [m35OrbitProj,hmap,ContinuousLinearMap.coe_coe] using
    m35_projection_unitary_transport rho hU (R.map (rho s)) g x

/-- Left translation permutes the actual finite group average. -/
theorem m35_orbit_mean_commutes (rho : G →* End ℂ W)
    (hU : ∀ s x y,⟪rho s x,rho s y⟫_ℂ=⟪x,y⟫_ℂ)
    (R : Submodule ℂ W) (g : G) :
    m35OrbitMean rho R*rho g=rho g*m35OrbitMean rho R := by
  ext x
  simp only [m35OrbitMean,Module.End.mul_apply,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  congr 1
  calc
    _ = ∑ s : G,m35OrbitProj rho R (g*s) (rho g x) :=
      (Equiv.sum_comp (Equiv.mulLeft g) (fun s => m35OrbitProj rho R s (rho g x))).symm
    _ = _ := Finset.sum_congr rfl fun s _=>m35_orbit_proj_transport rho hU R g s x

/-- Hermitian orbit average from the symmetry of each projection. -/
theorem m35_orbit_mean_symmetric (rho : G →* End ℂ W) (R : Submodule ℂ W) :
    (m35OrbitMean rho R).IsSymmetric := by
  intro x y
  simp only [m35OrbitMean,LinearMap.smul_apply,LinearMap.sum_apply,inner_smul_left,
    inner_smul_right, inner_sum, sum_inner]
  rw [map_inv₀, Complex.conj_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  exact (R.map (rho s)).inner_starProjection_left_eq_right x y

/-- The diagonal pairing of the average is the physical mean energy. -/
theorem m35_orbit_mean_energy (rho : G →* End ℂ W) (R : Submodule ℂ W) (x : W) :
    (⟪m35OrbitMean rho R x,x⟫_ℂ).re=
      (∑ s : G,‖(R.map (rho s)).starProjection x‖^2)/(Fintype.card G:ℝ) := by
  have hs (s : G) : (⟪m35OrbitProj rho R s x,x⟫_ℂ).re=‖(R.map (rho s)).starProjection x‖^2 :=
    (R.map (rho s)).re_inner_starProjection_eq_normSq x
  simp only [m35OrbitMean,LinearMap.smul_apply,LinearMap.sum_apply,inner_smul_left,
    sum_inner]
  rw [map_inv₀, Complex.conj_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [hs]
  ring

end Zeta23Arithmetic.Research.Step4Compression.Continuation
