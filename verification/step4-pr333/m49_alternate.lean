import Lean4Lean.Replay

/-! Replay both M49 scalar roots in separate empty kernel environments. -/
open Lean Lean4Lean.Replay

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let moduleName := `Zeta23Arithmetic.Research.Step4Compression.Continuation.M49Budget
  let roots := [
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_budget_eleven_half,
      "M49_FRESH_ALTERNATE_PASS"),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.m49_scalar_cancel,
      "M49_CANCEL_FRESH_ALTERNATE_PASS")]
  for (root, marker) in roots do
    let count ← replayFromFresh moduleName (verbose := false) (decl := some root)
    if count == 0 then
      throw <| IO.userError s!"No declarations were checked by Lean4Lean for {root}"
    IO.println s!"{marker} {count} replayed declarations"
  return 0
