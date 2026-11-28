import Zeta23WindowArithmetic.PrincipalWindowSupply
import DirectWindowAudit.Core

open Lean Elab Command DirectWindowAudit
open Zeta23WindowArithmetic

/- The input bundle is closed: no literature or arithmetic premise survives. -/
example : UpperTheory.Top.TopG ∧ UpperTheory.Top.VWin := arithmeticInputs

/- Independent expected surface: all real points on arbitrarily late windows,
   with no literature, arithmetic, zero-free, or native-energy premise. -/
example : ∀ t : ℝ, 0 < t → ∀ B : ℝ, ∃ Y : ℝ,
    max B 2 ≤ Y ∧
    ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
      Formalism.Gz x ≤ x ^ (1 / 2 + t) :=
  principal_original_windows

set_option maxHeartbeats 0 in
run_cmd
  let some inputs := (← getEnv).find? ``arithmeticInputs |
    throwError "missing arithmetic input bundle"
  let expected := mkApp2 (mkConst ``And)
    (mkConst ``UpperTheory.Top.TopG) (mkConst ``UpperTheory.Top.VWin)
  unless inputs.type == expected do
    throwError "wrong exact arithmetic input type; expected closed TopG ∧ VWin"
  audit ``arithmeticInputs .supplier
    [``UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter,
     ``UpperTheory.Zero.LLC.recTExists,
     ``UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound,
     ``GlobalTheory.Fc.forall_goal_of_shape_of_hyps,
     ``UpperTheory.Top.shape_closed_link_n_of_green,
     ``UpperTheory.One.vwin_of_row]
    []
  audit ``principal_original_windows .supplier
    [``arithmeticInputs, ``principal_level_kept, ``principal_level_gm_eq_Gz,
     ``principal_original_windows_of_inputs,
     ``UpperTheory.Comparison₂.level_gm_le_on_family_scales,
     ``UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter,
     ``UpperTheory.Zero.LLC.recTExists]
    [``principal_original_windows_of_inputs, ``arithmeticInputs]
