import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48StrongPrefixData
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.Targets

/-! Statement-only fixtures for the retained and attributed short routes. -/
open Parameters
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M48AttributedShort

def Normalization : Prop :=
  ∀ {P : Parameters} (D : Data P), Nonempty (M48Normalization D)

def StrongPrefix : Prop :=
  ∀ {P : Parameters} (D : Data P), Nonempty (M48StrongPrefix D)

def ExactShortOfRetainedSource : Prop :=
  ∀ {P : Parameters} (D : Data P), ExactShort D

def ExactShortOfAttributedSource : Prop :=
  Zeta23Arithmetic.Research.Step4Compression.S34Plus.short_family_covolume_independent_target

end Step4PR333Expected.M48AttributedShort
