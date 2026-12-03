import Lean4Lean.Replay

/-! Replay the two mandatory native source identities in separate empty kernel environments. -/
open Lean Lean4Lean.Replay

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let moduleName := `Zeta23.Step4Compression.Native.S5.SourceIdentity
  let roots := [
    (`Zeta23.Step4Compression.Native.S5.native_displacement_eq_terminal,
      "S500A_FRESH_ALTERNATE_PASS"),
    (`Zeta23.Step4Compression.Native.S5.native_prime_coefficient_eq,
      "S500B_FRESH_ALTERNATE_PASS")]
  for (root, marker) in roots do
    let count ← replayFromFresh moduleName (verbose := false) (decl := some root)
    if count == 0 then
      throw <| IO.userError s!"No declarations were checked by Lean4Lean for {root}"
    IO.println s!"{marker} {count} replayed declarations"
  return 0
