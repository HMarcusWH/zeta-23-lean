import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26RebaseDefinitions
import Zeta23.Step4Compression.Weighted.S1.Targets
import Zeta23.Step4Compression.Weighted.S2.Targets

open Parameters Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23.Step4Compression.Weighted.S1 Zeta23.Step4Compression.Weighted.S2
namespace Step4PR333Expected.TraceRemainingInputs

def Normalization : Prop :=
  M50TaggedSupply ↔ ∀ (P : Parameters) (D : Data P), Nonempty (M48Normalization D)

def Tolerance : Prop := AllowedToleranceUpper

def Population : Prop :=
  countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target

end Step4PR333Expected.TraceRemainingInputs
