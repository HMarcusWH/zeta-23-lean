import NativeTensor.S5
import Audit

open Zeta23.Step4Compression.Native.S5
example : S5Abs 1 ∧ S5Contract 1 0 := Zeta23.NativeTensor.orderOne
example : long_mobius_abs_supplier_independent_target := Zeta23.NativeTensor.absolute
example : long_mobius_contraction_supplier_independent_target := Zeta23.NativeTensor.contraction

set_option maxHeartbeats 0 in
run_cmd do
  NativeTensorAudit.audit ``Zeta23.NativeTensor.orderOne `NativeTensor.S5
    [``Zeta23.NativeTensor.jointHorizon, ``long_mobius_quotient_exact_rate]
