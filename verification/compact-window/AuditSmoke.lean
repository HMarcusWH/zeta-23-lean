import CompactWindowAudit.Core
import CompactWindowAudit.SmokeFixtures

open Lean Elab Command CompactWindowAudit CompactWindowFixtures

private def expectReject (label diagnostic : String) (test : CommandElabM Unit) : CommandElabM Unit := do
  let mut message : Option String := none
  try test catch ex => message := some (← ex.toMessageData.toString)
  let some diagnosticText := message | throwError "negative audit control accepted: {label}"
  unless (diagnosticText.splitOn diagnostic).length > 1 do
    throwError "control {label} failed for an unrelated reason: {diagnosticText}"
  logInfo m!"COMPACT_WINDOW_AUDIT_REJECTED {label}"

set_option maxHeartbeats 0 in
run_cmd
  audit ``good [] [] (some ``True) (fixture := true)
  expectReject "wrong type" "wrong exact root type"
    (audit ``good [] [] (some ``False) (fixture := true))
  expectReject "missing dependency" "required dependency missing"
    (audit ``good [``Nat] [] (fixture := true))
  expectReject "missing direct edge" "required direct proof edge missing"
    (audit ``good [] [``Nat] (fixture := true))
  expectReject "custom axiom" "forbidden axiom" (audit ``extraAxiom [] [] (fixture := true))
  expectReject "sorry" "sorryAx" (audit ``admitted [] [] (fixture := true))
  expectReject "hidden endpoint" "forbidden endpoint" (audit ``hiddenEndpoint [] [] (fixture := true))
  expectReject "type edge" "forbidden endpoint" (audit ``typeOnly [] [] (fixture := true))
  expectReject "constructor edge" "forbidden endpoint" (audit ``structuralEndpoint [] [] (fixture := true))
  expectReject "definitional RH alias" "unconditional RH dependency" (audit ``hiddenRH [] [] (fixture := true))
  expectReject "production fixture origin" "forbidden origin" (audit ``good [] [])
  expectReject "route boundary" "forbidden route dependency"
    (audit ``good [] [] (forbidden := [``True.intro]) (fixture := true))
  logInfo "COMPACT_WINDOW_AUDIT_CONTROLS_PASS"
