import Zeta23Arithmetic.Research.Step4Compression.Continuation.SelectedEndpointCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23.Step4Compression.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

/-- Source candidate through the actual selected-family aggregate witness
and the active M51 signed-selector route. Qualification and admission are
separate. -/
theorem riemannHypothesis_s34plus_selected_endpoint : RiemannHypothesis :=
  rh_of_principal_upper_family (principal_upper_family_of_parameter_upper
    (parameter_upper_of_star m51_signed_selector_candidate
      (fun P D => star_of_aggregate_receipt D
        (aggregate_supplier_of_full_receipts selected_endpoint_full_aggregate_supplier P D))))

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
