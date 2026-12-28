import NativeTensor.C1
import Audit

example : Zeta23.OPICARound4.ArithmeticFrontier.CofinalMomentSliceVanishingErrorBounds :=
  Zeta23.NativeTensor.nativeC1

set_option maxHeartbeats 0 in
run_cmd do
  NativeTensorAudit.audit ``Zeta23.NativeTensor.nativeC1 `NativeTensor.C1
    [``Zeta23.NativeTensor.matchedEnergy,
     ``Zeta23.OPICATerminal.bothParityPowerComparison_proved,
     ``Zeta23.OPICATerminal.LiteralRampBound.literal_ramp_abs_le_displacement,
     ``Zeta23.RHReference.literal_energy_eventually_le,
     ``Zeta23.RHReference.eventually_scaled_energy_small,
     ``Zeta23.RHReference.c1_of_fixed_energy_upper]
