import Zeta23Arithmetic.New.Endgame.OneSidedCriterion

namespace Zeta23.Step4Compression.Analytic.GWIN
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

def momentBound (E : ℝ → ℝ) (R t : ℝ) : Prop :=
  (∀ v ≥ 0, |E v| ≤ t * Real.exp v) ∧ ∀ k : ℕ,
    let F v := v ^ k * Real.exp (-3 * v) * E v
    IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ (k.factorial : ℝ) * t / R ^ k

theorem common_polar_moment_radius (E E' : ℝ → ℝ) (r r' : ℂ → ℂ)
    (h : IsPolar E r) (h' : IsPolar E' r') :
    ∃ R : ℝ, 3 < R ∧ R < 4 ∧
      ∀ᶠ t : ℝ in atTop, momentBound E R t ∧ momentBound E' R t := by
  obtain ⟨R, c, d, p, q⟩ :=
    (h.eventually_moment_le.and
      (h'.eventually_moment_le.and (Ioo_mem_nhdsGT (show (3 : ℝ) < 4 by norm_num)))).exists
  refine ⟨R, p, q, ?_⟩
  filter_upwards [c, d] with t ht ht'
  exact ⟨ht, ht'⟩

theorem gamma_weight_normalization (k : ℕ) :
    let Z : ℝ := (k.factorial : ℝ) / (3 : ℝ)^(k+1)
    0 < Z ∧ (∫ v : ℝ in Ioi 0, v^k * Real.exp (-3*v) / Z) = 1 := by
  dsimp
  have hZ : 0 < (k.factorial : ℝ) / (3 : ℝ)^(k+1) := by positivity
  have I : ∫ v : ℝ in Ioi 0, v^k * Real.exp (-3*v) =
      (k.factorial : ℝ) / (3 : ℝ)^(k+1) := by
    exact_mod_cast (laplace_pow (s := (3 : ℂ)) (by norm_num) k)
  refine ⟨hZ, ?_⟩
  rw [integral_div, I, div_self (ne_of_gt hZ)]

end
end Zeta23.Step4Compression.Analytic.GWIN
