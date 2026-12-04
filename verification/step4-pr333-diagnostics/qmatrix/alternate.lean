import Lean4Lean.Replay

/-! Check each registered theorem in a fresh Lean4Lean environment. -/
open Lean Lean4Lean.Replay

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let moduleName := `Zeta23Arithmetic.Research.Step4Compression.S4Q.QuotientCovolume
  let roots := #[`Zeta23Arithmetic.Research.Step4Compression.S4Q.gram_block_schur_quotient_det,
    `Zeta23Arithmetic.Research.Step4Compression.S4Q.psd_gram_singular_prefix_det_zero,
    `Zeta23Arithmetic.Research.Step4Compression.S4Q.quotient_gram_det_le_trace_power]
  for root in roots do
    let count ← replayFromFresh moduleName (verbose := false) (decl := some root)
    if count == 0 then throw <| IO.userError s!"No declarations checked for {root}"
    IO.println s!"QMATRIX_FRESH {root} {count}"
  return 0
