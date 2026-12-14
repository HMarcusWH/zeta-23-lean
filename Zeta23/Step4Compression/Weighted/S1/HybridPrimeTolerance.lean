import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RowPositiveRates
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff

/-! First-scale upper bound used by both weighted routes. The prefix uses the
M48 hybrid normalization, including the retained served-prime and level-prime
arithmetic. The positive-row comparison gives the coefficient 23/2. M51
uses the retained polar-moment estimate. -/
namespace Zeta23.Step4Compression.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Fix the allowed prime and its tolerance before choosing an eventual cutoff. -/
theorem fixed_prime_tolerance_via_m48_hybrid : AllowedToleranceUpper :=
  m50_allowed_tolerance_of_row_pos m50_tagged_supply_of_m48_hybrid m51_schedule_candidate

end Zeta23.Step4Compression.Weighted
