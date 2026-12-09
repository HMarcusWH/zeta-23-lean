import Lean
import R2SelectedDiagonalExpected
import R2SelectedCarrierExpected
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedDiagonalPrice

/-!
Supplemental exact-expression and rejection probe. Compile both expected-only
modules first; they do not import the new proof module. This is not a full
four-channel closure, dependency rebuild, or alternate-kernel receipt.
-/
open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  let exactTypes : List (Name × Name) := [
    (`Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix,
      `R2S34PlusExpected.DiagonalLocal),
    (`Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index,
      `R2S34PlusExpected.DiagonalIndex),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.q,
      `R2S34PlusExpected.CarrierQ),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.q_pos,
      `R2S34PlusExpected.CarrierQPos),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.scale,
      `R2S34PlusExpected.CarrierScale),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.t,
      `R2S34PlusExpected.CarrierT),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.count,
      `R2S34PlusExpected.CarrierCount),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.n,
      `R2S34PlusExpected.CarrierN),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.y,
      `R2S34PlusExpected.CarrierY),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.independent,
      `R2S34PlusExpected.CarrierIndependent),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.near,
      `R2S34PlusExpected.CarrierNear),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.member,
      `R2S34PlusExpected.CarrierMember),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.covolume,
      `R2S34PlusExpected.CarrierCovolume)]
  for (root, expected) in exactTypes do
    let actual ← Meta.inferType (mkConst root)
    unless ← Meta.isDefEq actual (mkConst expected) do
      throwError "R2 selected exact-type mismatch: {root}"
    logInfo "R2_SELECTED_EXACT_TYPE {root}"
  let exactValues : List (Name × Name) := [
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedIndexSupply,
      `R2S34PlusExpected.SelectedSupply),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ExceptionalMatricesOn,
      `R2S34PlusExpected.ExceptionalMatrices)]
  for (root, expected) in exactValues do
    unless ← Meta.isDefEq (mkConst root) (mkConst expected) do
      throwError "R2 selected definition mismatch: {root}"
    logInfo "R2_SELECTED_EXACT_DEFINITION {root}"
  let wrongTypes : List (Name × Name × String) := [
    (`Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix,
      `R2S34PlusExpected.WrongDiagonalMissingLog, "missing_log_p"),
    (`Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index,
      `R2S34PlusExpected.WrongDiagonalDoubleLevel, "double_level_charge"),
    (`Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix,
      `R2S34PlusExpected.WrongDiagonalIdentityTwist, "identity_only_twist"),
    (`Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix.scale,
      `R2S34PlusExpected.WrongScaleOnlyLevel, "lost_all_prime_scale")]
  for (root, wrong, label) in wrongTypes do
    let actual ← Meta.inferType (mkConst root)
    if ← Meta.isDefEq actual (mkConst wrong) then
      throwError "R2 selected negative type accepted: {label}"
    logInfo "R2_SELECTED_NEGATIVE_REJECTED {label}"
  for (wrong, label) in [
      (`R2S34PlusExpected.WrongFamilyAfterLocal, "family_after_local_choices"),
      (`R2S34PlusExpected.WrongAddedDeltaSign, "added_delta_sign")] do
    if ← Meta.isDefEq
        (mkConst `Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedIndexSupply)
        (mkConst wrong) then
      throwError "R2 selected negative definition accepted: {label}"
    logInfo "R2_SELECTED_NEGATIVE_REJECTED {label}"

#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_local_matrix
#print axioms Zeta23Arithmetic.Research.Step4Compression.S34Plus.selected_diagonal_index
