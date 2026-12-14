import Zeta23.Step4Compression.Weighted.S2.SelectedPrimeResidueNecessity
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorResidueCancellation

/-!
A selected-prime cancellation criterion with the same quantifier order as S2.
Only one allowed prime is requested for each exponent and finite height. The
prime and a strictly smaller residue cutoff are fixed before the real horizon.

Necessity uses the conditional Landau argument. Sufficiency uses the actual
signed explicit formula with `SevenEighthsNonvanishing` as an explicit premise.
Neither direction supplies the missing arithmetic cancellation estimate.
-/

namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal.Weighted Filter Real
open Zeta23.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation
noncomputable section

/-- The strict gap absorbs the amplitude supplied by the actual contour bound.
The chosen prime remains fixed throughout the eventual estimate. -/
theorem selected_prime_pointwise_supplier_of_residue_cancellation
    (hNV : SevenEighthsNonvanishing)
    (hs : selected_residue_cancellation_target) :
    selected_prime_pointwise_supplier_target := by
  intro β T hβ hβ1 hT
  obtain ⟨d, hd, hAvoid, θ, hθ, hθβ, hcancel⟩ := hs β T hβ hβ1 hT
  obtain ⟨K, _, hbound⟩ := primeError_bound_of_weighted_residue_cancellation hNV d hd
    (θ := θ) (by linarith) hcancel
  obtain ⟨B, hB⟩ := eventual_strict_power_gap (β - 1) (θ - 1) K (by linarith)
  refine ⟨d, hd, hAvoid, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop B] with x hx hxB
  exact ((le_abs_self _).trans (hbound x hx)).trans (hB x hxB).le

/-- With the explicit contour input, the exact S2 target is equivalent to a
selected fixed-prime cancellation target. This is a conditional equivalence,
not a proof of either supplier. -/
theorem selected_prime_pointwise_supplier_iff_residue_cancellation
    (hNV : SevenEighthsNonvanishing) :
    selected_prime_pointwise_supplier_target ↔ selected_residue_cancellation_target :=
  ⟨selected_residue_cancellation_of_pointwise_supplier,
    selected_prime_pointwise_supplier_of_residue_cancellation hNV⟩

end
end Zeta23.Step4Compression.Weighted.S2
