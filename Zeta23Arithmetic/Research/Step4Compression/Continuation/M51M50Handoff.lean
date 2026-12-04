import Zeta23.Step4Compression.Analytic.GWIN.M51PolarWindow
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorAdapters

/-! The analytic candidate supplies the restricted selector interface without
assuming M50TaggedSupply. Downstream arithmetic qualification stays separate. -/
noncomputable section
open Real Set Filter Parameters
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23.Step4Compression.Analytic.GWIN
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem m51_signed_selector_candidate : SignedSelector := by
  intro E E' r r' h h'
  exact m51_original_signed_window E E' r r' h h'

theorem m51_restricted_selector_candidate : M50RestrictedSelector :=
  m50_restricted_of_signed m51_signed_selector_candidate

theorem m51_schedule_candidate : M50SelectorSchedule :=
  m50_schedule_of_restricted m51_restricted_selector_candidate

end Zeta23Arithmetic.Research.Step4Compression.Continuation
