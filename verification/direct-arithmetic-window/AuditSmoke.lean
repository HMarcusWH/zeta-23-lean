import DirectWindowAudit.Core
import DirectWindowAudit.SmokeFixtures

open Lean Elab Command DirectWindowAudit DirectWindowFixtures

private def expectReject (label diagnostic : String) (test : CommandElabM Unit) : CommandElabM Unit := do
  let mut message : Option String := none
  try test catch ex => message := some (← ex.toMessageData.toString)
  let some diagnosticText := message | throwError "negative audit control accepted: {label}"
  unless (diagnosticText.splitOn diagnostic).length > 1 do
    throwError "control {label} failed for an unrelated reason: {diagnosticText}"
  logInfo m!"DIRECT_WINDOW_AUDIT_REJECTED {label}"

set_option maxHeartbeats 0 in
run_cmd
  audit ``good .fixture [] [] (some ``True)
  expectReject "wrong type" "wrong exact root type" (audit ``good .fixture [] [] (some ``False))
  expectReject "missing dependency" "required dependency missing" (audit ``good .fixture [``Nat] [])
  expectReject "custom axiom" "forbidden axiom" (audit ``extraAxiom .fixture [] [])
  expectReject "sorry" "sorryAx" (audit ``admitted .fixture [] [])
  expectReject "hidden endpoint" "forbidden endpoint" (audit ``hiddenEndpoint .fixture [] [])
  expectReject "type edge" "forbidden endpoint" (audit ``typeOnly .fixture [] [])
  expectReject "constructor edge" "forbidden endpoint" (audit ``structuralEndpoint .fixture [] [])
  expectReject "definitional RH alias" "unconditional RH dependency" (audit ``hiddenRH .fixture [] [])
  expectReject "production fixture origin" "forbidden origin" (audit ``good .terminal [] [])

  -- Exercise the exact declaration/origin guard used by production audits.
  -- Synthetic name/origin pairs check policy only; they are not proof receipts.
  for (n, origin) in
      [(`Zeta23.OPICARound6.PrimeDeficit.literalG, `Zeta23.OPICARound6.PrimeDeficit.Source),
       (`Zeta23.RHReference.LiteralWindowUpper, `Zeta23.RHReference.DirectWindowContract),
       (`Zeta23.RHReference.LiteralWindowUpper._proof_1, `Zeta23.RHReference.DirectWindowContract),
       (`Zeta23.RHReference.LiteralWindowUpper._proof_2, `Zeta23.RHReference.DirectWindowContract),
       (`Zeta23.RHReference.CofinalLiteralWindowUpper, `Zeta23.RHReference.DirectWindowContract),
       (`Zeta23.RHReference.DirectArithmeticWindowSupply, `Zeta23.RHReference.DirectWindowContract),
       (`Zeta23.RHReference.originalGz_eq_literalG, `Zeta23.RHReference.DirectWindowSource),
       (`Zeta23.RHReference.principal_literal_windows, `Zeta23.RHReference.DirectWindowSource),
       (`Zeta23WindowArithmetic.arithmeticInputs, `Zeta23WindowArithmetic.ProvedInputs),
       (`Formalism.Gz, `Formalism.StatementOC),
       (`True, `Init.Prelude)] do
    checkOrigin n origin .source
  checkOrigin ``Zeta23.RHReference.originalGz_eq_literalG._proof_fixture_two
    `Zeta23.RHReference.DirectWindowSource .source
  checkOrigin ``Zeta23.RHReference.principal_literal_windows._proof_fixture_three
    `Zeta23.RHReference.DirectWindowSource .source
  logInfo "DIRECT_WINDOW_SOURCE_ORIGIN_POSITIVE_CONTROLS_PASS"

  expectReject "source energy in allowed module" "forbidden native source dependency"
    (checkOrigin `Zeta23.OPICARound6.PrimeDeficit.literalGEnergy
      `Zeta23.OPICARound6.PrimeDeficit.Source .source)
  expectReject "source energy contract in allowed module" "forbidden native source dependency"
    (checkOrigin `Zeta23.RHReference.CofinalWindowEnergyUpper
      `Zeta23.RHReference.DirectWindowContract .source)
  expectReject "source declaration with wrong allowed origin" "forbidden native source dependency"
    (checkOrigin `Zeta23.RHReference.originalGz_eq_literalG
      `Zeta23.RHReference.DirectWindowContract .source)
  expectReject "source C1 consumer" "forbidden origin"
    (checkOrigin `Zeta23.RHReference.c1_of_direct_windows
      `Zeta23.RHReference.CofinalEnergyClosure .source)
  expectReject "source generated-pair consumer" "forbidden origin"
    (checkOrigin `Zeta23.RHReference.generated_pair_excludes_c1
      `Zeta23.RHReference.Step123MomentHandoff .source)
  expectReject "source non-numeral auxiliary" "non-numeral auxiliary"
    (checkOrigin ``Zeta23.RHReference.originalGz_eq_literalG._proof_fixture_nonNumeral
      `Zeta23.RHReference.DirectWindowSource .source)
  expectReject "source unapproved numeral auxiliary" "non-numeral auxiliary"
    (checkOrigin ``Zeta23.RHReference.originalGz_eq_literalG._proof_fixture_four
      `Zeta23.RHReference.DirectWindowSource .source)
  expectReject "source auxiliary with foreign root" "forbidden native source dependency"
    (checkOrigin ``Zeta23.RHReference.unrelated_source_helper._proof_fixture_two
      `Zeta23.RHReference.DirectWindowSource .source)
  expectReject "source auxiliary with wrong allowed origin" "forbidden native source dependency"
    (checkOrigin ``Zeta23.RHReference.originalGz_eq_literalG._proof_fixture_two
      `Zeta23.RHReference.DirectWindowContract .source)
  expectReject "source missing auxiliary" "uninspectable native source auxiliary"
    (checkOrigin `Zeta23.RHReference.originalGz_eq_literalG._proof_fixture_missing
      `Zeta23.RHReference.DirectWindowSource .source)
  expectReject "source fixture origin" "forbidden origin" (audit ``good .source [] [])
  logInfo "DIRECT_WINDOW_SOURCE_ORIGIN_CONTROLS_PASS"
  logInfo "DIRECT_WINDOW_AUDIT_CONTROLS_PASS"
