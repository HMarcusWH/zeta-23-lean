import Lean4Lean.Replay

open Lean Lean4Lean.Replay

unsafe def main (args : List String) : IO UInt32 := do
  let [mod, root] := args | throw <| IO.userError "Expected a module and a theorem name"
  initSearchPath (← findSysroot)
  let count ← replayFromFresh mod.toName (verbose := false) (decl := some root.toName)
  if count == 0 then throw <| IO.userError s!"No declarations checked for {root}"
  IO.println s!"GENERIC_FRESH {mod} {root} {count}"
  return 0
