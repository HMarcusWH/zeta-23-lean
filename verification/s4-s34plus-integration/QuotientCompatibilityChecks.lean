import QuotientCompatibilityExpected
import Zeta23.Step4Compression.Common.ValuationQuotientCompatibility

/-!
Literal consumer and exact elaborated-type checks for the three compatibility
interfaces. The expected definitions are independently frozen before this
module and the new compatibility candidate. These checks do not qualify the
canonical nine generic roots or any arithmetic M48/S4/S34+ declaration.
-/

open S4S34PlusIntegrationExpected.QuotientCompatibility

example : Extraction :=
  @Zeta23.Step4Compression.Common.exists_irredundant_span_modulo

example : Independence :=
  @Zeta23.Step4Compression.Common.independent_of_irredundant_span_modulo

example : ScalarMatrix :=
  @Zeta23.Step4Compression.Common.exists_irredundant_quotient_pivot_matrix

open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let pairs : List (Name × Name) := [
    (`Zeta23.Step4Compression.Common.exists_irredundant_span_modulo,
      `S4S34PlusIntegrationExpected.QuotientCompatibility.Extraction),
    (`Zeta23.Step4Compression.Common.independent_of_irredundant_span_modulo,
      `S4S34PlusIntegrationExpected.QuotientCompatibility.Independence),
    (`Zeta23.Step4Compression.Common.exists_irredundant_quotient_pivot_matrix,
      `S4S34PlusIntegrationExpected.QuotientCompatibility.ScalarMatrix)]
  for (candidate, expected) in pairs do
    let c ← getConstInfo candidate
    let e ← getConstInfo expected
    match c with
    | .thmInfo _ => pure ()
    | _ => throwError "Compatibility candidate {candidate} is not a theorem"
    match e with
    | .defnInfo _ => pure ()
    | _ => throwError "Compatibility expected statement {expected} is not a definition"
    unless c.numLevelParams == e.numLevelParams do
      throwError "Compatibility rigid universe arity mismatch for {candidate}"
    let levels := (List.range c.numLevelParams).map fun i =>
      Level.param (Name.num (Name.mkSimple "quotientCompatibilityRigidUniverse") i)
    let actual ← Meta.inferType (mkConst candidate levels)
    let wanted := mkConst expected levels
    unless ← Meta.isProp wanted do
      throwError "Compatibility expected definition {expected} is not a proposition"
    unless ← Meta.isDefEq actual wanted do
      throwError "Compatibility exact elaborated type mismatch for {candidate}"
    Lean.logInfo m!"QUOTIENT_COMPATIBILITY_EXACT_TYPE_PASS {candidate}"

#print axioms Zeta23.Step4Compression.Common.exists_irredundant_span_modulo
#print axioms Zeta23.Step4Compression.Common.independent_of_irredundant_span_modulo
#print axioms Zeta23.Step4Compression.Common.exists_irredundant_quotient_pivot_matrix
