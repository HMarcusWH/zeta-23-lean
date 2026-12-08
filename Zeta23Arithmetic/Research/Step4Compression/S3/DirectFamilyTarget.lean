import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets

namespace Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- The S3.12 direct-enough contract keeps the original short-family
quantifiers, integral index and covolume bound at every embedding. -/
def exists_family_covolumeSq_le_via_projected_coverage_direct_target : Prop :=
  ∀ {P : Parameters} (D : Data P), ExactShort D

end Zeta23Arithmetic.Research.Step4Compression.S3
