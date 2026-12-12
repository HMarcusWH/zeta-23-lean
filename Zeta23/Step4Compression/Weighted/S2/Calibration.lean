import Zeta23.Step4Compression.Weighted.S2.Targets
import Zeta23Arithmetic.NativePrincipal

noncomputable section
namespace Zeta23.Step4Compression.Weighted.S2
open Zeta23.OPICATerminal.Weighted Filter

/-- Historical control only. The old principal arithmetic upper is
intentionally retained here, and this module is forbidden in independent
candidate replay. This root supplies no independent arithmetic claim. -/
theorem selected_prime_historical_calibration :
    selected_prime_pointwise_supplier_target := by
  intro β T hβ hβ1 hT
  obtain ⟨d,hd,hAvoid⟩ := exists_allowed_twistsAvoid (b:=β) (T:=T) hβ
  exact ⟨d,hd,hAvoid,(Zeta23Arithmetic.Principal.principal_weighted_upper
    hβ hβ1 d hd).2⟩

end Zeta23.Step4Compression.Weighted.S2
