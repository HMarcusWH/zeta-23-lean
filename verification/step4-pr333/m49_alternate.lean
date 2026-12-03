import Lean4Lean.Replay

/-! Select the audited M49 budget root for an empty-environment alternate replay. -/
open Lean Lean4Lean.Replay

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let moduleName := `Zeta23Arithmetic.Research.Step4Compression.Continuation.M49Budget
  let root := `Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_budget_eleven_half
  let count ← replayFromFresh moduleName (verbose := false) (decl := some root)
  if count == 0 then
    throw <| IO.userError "No declarations were checked by Lean4Lean"
  IO.println s!"M49_FRESH_ALTERNATE_PASS {count} replayed declarations"
  return 0
