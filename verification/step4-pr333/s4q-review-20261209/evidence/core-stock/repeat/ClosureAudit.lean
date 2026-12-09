import Step4Closure
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ClearingArithmetic
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  Step4Closure.exportClosure #[
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_clearing_product_ne_zero, `Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ClearingArithmetic),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.m55_step_product_dvd, `Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ClearingArithmetic)
  ] "/tmp/s4q-qualification-recovery/core-stock-2/repeat/dependency-closure.jsonl"
