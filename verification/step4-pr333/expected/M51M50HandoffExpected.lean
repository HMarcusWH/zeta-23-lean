import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorData
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! M51, Section 5, requires the exact existing M50 proposition interfaces.
The fixture imports the retained definitions and leaves their proofs separate. -/
namespace Step4PR333Expected.M51M50Handoff

open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation

def Signed : Prop := SignedSelector

def Restricted : Prop := M50RestrictedSelector

def Schedule : Prop := M50SelectorSchedule

end Step4PR333Expected.M51M50Handoff
