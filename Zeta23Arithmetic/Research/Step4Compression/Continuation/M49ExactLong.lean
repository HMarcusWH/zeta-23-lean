import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightReceipts

/-! Arbitrary-prefix direct full-Gram branch. The eighth complement
price gives 5/2 instead of 3 in the old near-spanning long estimate.
This remains conditional on the actual PeriodGeneratorSpan candidate. -/
noncomputable section
open Real Finset Module Submodule Parameters LevelPlaces.LevelForm
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters}

/-- The old quantified interface, strengthened only in the conclusion.
Neither positive row rank nor positive prefix length is assumed. -/
theorem m49_long_five_halves (D : Data P) (hgen : PeriodGeneratorSpan D)
    (n : ℕ) (y : Fin n → D.rows) (δ V : ℝ)
    (hi : LinearIndependent ℂ y) (hnear : (1-4/D.b^2)*D.rowDim≤n)
    (hI : D.IndexLe y δ) (hy : ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp V) :
    (D.rowDim:ℝ)*(D.mainHeight-(5/2:ℝ)*(D.logB*D.budget))≤V+2*δ := by
  obtain ⟨w⟩ := m49_fixed_completion_exists D n y V δ hgen hi hI hy
  have hl := m49_paired_lower w
  have hp := m49_price_eighth w
  have hdim : (D.rowDim:ℝ)=n+w.k := by exact_mod_cast w.dim_eq
  have hb : 0<D.b := Data.HasLogBound.pos D
  have hk : (w.k:ℝ)≤4/D.b^2*D.rowDim := by nlinarith only [hnear,hdim]
  have hpaid := mul_le_mul_of_nonneg_right hk (show 0≤D.b^3/8 by positivity)
  have heq : (4/D.b^2*(D.rowDim:ℝ))*(D.b^3/8)=(D.rowDim:ℝ)*D.b/2 := by
    field_simp [hb.ne'] <;> ring
  rw [heq] at hpaid
  have hL : D.b≤D.logB*D.budget := D.le_of_hasLogBound
  have hDL := mul_le_mul_of_nonneg_left hL (show 0≤(D.rowDim:ℝ) by positivity)
  nlinarith only [hl,hp,hpaid,hDL]

theorem m49_exact_long_direct (D : Data P) (hgen : PeriodGeneratorSpan D) : ExactLong D := by
  intro n y δ V hi hnear hI hy
  have h := m49_long_five_halves D hgen n y δ V hi hnear hI hy
  have hL : 0<D.logB*D.budget := Data.HasLogBound.pos D
  have hdL : 0≤(D.rowDim:ℝ)*(D.logB*D.budget) := by positivity
  nlinarith only [h,hdL]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
