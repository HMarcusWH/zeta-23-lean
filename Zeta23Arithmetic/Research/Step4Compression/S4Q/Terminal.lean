import Zeta23Arithmetic.Research.Step4Compression.S4Q.IndependentSupplier
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff

/-! The quotient star bound holds at every rebased datum. -/
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23.Step4Compression.Weighted
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

theorem riemannHypothesis_s4_quotient_completion : RiemannHypothesis :=
  rh_of_principal_upper_family <| principal_upper_family_of_parameter_upper <|
    parameter_upper_of_star m51_signed_selector_candidate fun P D =>
      star_inequality_via_quotient_completion (D := D)

end Zeta23Arithmetic.Research.Step4Compression.S4Q
