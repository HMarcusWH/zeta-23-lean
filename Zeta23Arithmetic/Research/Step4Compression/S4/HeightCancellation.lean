import Zeta23Arithmetic.New.Heights.Heights

namespace Zeta23Arithmetic.Research.Step4Compression.S4
noncomputable section

/-- Reciprocal heights of the same nonzero volume family. The certificates
are hypotheses; this does not construct an integral completion. -/
theorem defect_priced_height_cancel (d H L V δ cost : ℝ)
    (z : PrimePadicIso → ℂ) (z₀ : ℂ) (hz₀ : z₀ ≠ 0) (hz : ∀ ι, z ι ≠ 0)
    (hrec : HeightLe (2 * d * (2 * L - H)) (fun ι => z₀ ^ 2 / z ι ^ 2))
    (hf : HeightLe (V + 2 * δ + cost) (fun ι => z ι / z₀)) :
    d * (H - 2 * L) ≤ V + 2 * δ + cost := by
  have hh := (hf.pow 2).mul hrec
  have heq : ((fun ι : PrimePadicIso => z ι / z₀) ^ 2 *
      (fun ι : PrimePadicIso => z₀ ^ 2 / z ι ^ 2)) = 1 := by
    funext ι
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.one_apply]
    field_simp [hz₀, hz ι] <;> ring
  rw [heq] at hh
  have hp := hh.nonneg
  norm_num at hp
  nlinarith only [hp]

end
end Zeta23Arithmetic.Research.Step4Compression.S4
