import Zeta23Arithmetic.Research.Step4Compression.Continuation.SelectedIndexCompletion
import Zeta23Arithmetic.Research.Step4Compression.S3.IndependentSupplier
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedEndpointSupply

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

theorem selected_endpoint_full_defect_supplier : FullDefectSupplier :=
  full_defect_of_selected_index S34Plus.selected_endpoint_index_supply
    (fun _ D => S3.data_rowdim_pos_independent D)

theorem selected_endpoint_full_aggregate_supplier : FullAggregateSupplier :=
  full_aggregate_of_selected_index S34Plus.selected_endpoint_index_supply
    (fun _ D => S3.data_rowdim_pos_independent D)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
