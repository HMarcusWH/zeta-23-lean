import Zeta23.Step4Compression.Native.S5.TypeITransport

noncomputable section
open Real Set Filter MeasureTheory
open scoped BigOperators Topology
open Zeta23.Step4Compression.Native.S5
namespace Zeta23.Step4Compression.Native.S5Prefix

/-- S5.P06: the complete arbitrary fixed cutoff price, from the all-order
sampling EM and exact local removal. The logarithmic upper exponent is
max(0,1/2-2jα), including the equality case. -/
theorem typeI_cutoff_exponent_tradeoff (j : ℕ) (α : ℝ)
    (hj : 1≤j) (hα : 0<α) (hα1 : α<1) :
    ∃ C : ℝ,0≤C ∧
      (∀ X : ℝ,admissibleX X→0≤typeIErrorPrice j α C X ∧
        |localQuotient j X-longQuotient j α X|≤typeIErrorPrice j α C X) ∧
      ∀ ε>0,∀ᶠ X : ℝ in atTop,
        log (1+typeIErrorPrice j α C X)/log X ≤ max 0 (1/2-2*(j:ℝ)*α)+ε := by
  obtain ⟨C,hC,h⟩ := typeI_quotient_error j α hj hα hα1
  exact ⟨C,hC,h,typeI_error_rate_upper j α C hC⟩

end Zeta23.Step4Compression.Native.S5Prefix
