import Zeta23.RHReference.Perron.LiteralPerronShift

/-! Infinite-height limit of rectangles with varying residue sums. -/
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology Interval

namespace Zeta23.Step4Compression.Analytic.Perron

/-- A common sequence of heights suffices for both horizontal sides.
The limit applies even when the enclosed residue sum varies with the height. -/
theorem tendsto_rectangle_integral_of_height_sequence
    (f : ℂ → ℂ) (σ c : ℝ) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (right : Integrable fun t : ℝ => f (c+t*I)) (left : Integrable fun t : ℝ => f (σ+t*I))
    (bottom : Tendsto (fun n => HIntegral f σ c (-(T n))) atTop (𝓝 0))
    (top : Tendsto (fun n => HIntegral f σ c (T n)) atTop (𝓝 0)) :
    Tendsto (fun n => RectangleIntegral' f ((σ : ℂ) - T n * I) ((c : ℂ) + T n * I))
      atTop (𝓝 (VerticalIntegral' f c - VerticalIntegral' f σ)) := by
  have vertical (u : ℝ) (hu : Integrable fun t : ℝ => f (u+t*I)) :
      Tendsto (fun n => VIntegral f u (-(T n)) (T n)) atTop (𝓝 (VerticalIntegral f u)) :=
    tendsto_const_nhds.smul
      (intervalIntegral_tendsto_integral hu (tendsto_neg_atTop_atBot.comp hT) hT)
  have both : Tendsto (fun n => RectangleIntegral f ((σ : ℂ) - T n * I) ((c : ℂ) + T n * I))
      atTop (𝓝 (VerticalIntegral f c - VerticalIntegral f σ)) := by
    simpa [RectangleIntegral, Complex.mul_re, Complex.mul_im] using
      ((bottom.sub top).add (vertical c right)).sub (vertical σ left)
  let scale : ℂ := 1 / (2 * (Real.pi : ℂ) * I)
  have K : Tendsto (fun _ : ℕ => scale) atTop (𝓝 scale) := tendsto_const_nhds
  simpa only [VerticalIntegral', RectangleIntegral', smul_sub] using K.smul both

end Zeta23.Step4Compression.Analytic.Perron
