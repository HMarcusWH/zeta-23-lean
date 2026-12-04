import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PhysicalBlocks
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets

/-! The energy and genuine block inputs are explicit in the archive contract. -/
namespace Step4PR333Expected.M35PhysicalBlocksReceiver
open Zeta23Arithmetic.Research.Step4Compression.S3

def ConditionalIsotypicCertificate : Prop := ∀ {P} (D : Data P),
  D.M35LiftedEnergyReceipt → D.M35PhysicalBlocks → SourceIsotypicCertificate D

end Step4PR333Expected.M35PhysicalBlocksReceiver
