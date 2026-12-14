import Lean4Lean.Replay

/-! Recheck the mandatory S34S.01 root in a fresh Lean4Lean environment. -/
open Lean Lean4Lean.Replay

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let root := `Zeta23Arithmetic.Research.Step4Compression.S34Slack.remainder_bound_of_power_slack_budget
  let moduleName := `Zeta23Arithmetic.Research.Step4Compression.S34Slack.RelaxedScaleBalance
  let count ← replayFromFresh moduleName (verbose := false) (decl := some root)
  if count == 0 then
    throw <| IO.userError s!"No declarations were checked by Lean4Lean for {root}"
  IO.println s!"S34S01_FRESH_ALTERNATE_PASS {count} replayed declarations"
  return 0
