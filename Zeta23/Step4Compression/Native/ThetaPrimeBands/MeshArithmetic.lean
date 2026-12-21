import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact rational phase-node arithmetic

These are universal finite identities for the actual rational nodes in the
archived theta bridge Section 4. They preserve the factored numerators and
denominators required by the endpoint valuation argument. Cell-count,
rounding, lift, and trim estimates remain separate obligations.
-/

namespace Zeta23.Step4Compression.Native.ThetaPrimeBands

def phaseNode (D k : ℕ) : ℚ :=
  (((D : ℚ) + 1) * ((D : ℚ) + k)) /
    ((D : ℚ) * ((D : ℚ) + k + 1))

theorem phase_node_offset (D k : ℕ) (hD : 0 < D) :
    phaseNode D k = 1 + (k : ℚ) / ((D : ℚ) * ((D : ℚ) + k + 1)) := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsum : (D : ℚ) + k + 1 ≠ 0 := by positivity
  unfold phaseNode
  field_simp
  ring

theorem phase_node_zero (D : ℕ) (hD : 0 < D) : phaseNode D 0 = 1 := by
  rw [phase_node_offset D 0 hD]
  norm_num

theorem phase_node_increment (D k : ℕ) (hD : 0 < D) :
    phaseNode D (k + 1) - phaseNode D k =
      ((D : ℚ) + 1) / ((D : ℚ) * ((D : ℚ) + k + 1) * ((D : ℚ) + k + 2)) := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsum1 : (D : ℚ) + k + 1 ≠ 0 := by positivity
  have hsum2 : (D : ℚ) + k + 2 ≠ 0 := by positivity
  rw [phase_node_offset D (k + 1) hD, phase_node_offset D k hD]
  push_cast
  have heq : (D : ℚ) + (k + 1) + 1 = D + k + 2 := by ring
  rw [heq]
  field_simp
  ring

theorem phase_node_lt_succ (D k : ℕ) (hD : 0 < D) :
    phaseNode D k < phaseNode D (k + 1) := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have h := phase_node_increment D k hD
  have hpos : (0 : ℚ) < ((D : ℚ) + 1) /
      ((D : ℚ) * ((D : ℚ) + k + 1) * ((D : ℚ) + k + 2)) := by positivity
  linarith

theorem phase_node_strictMono (D : ℕ) (hD : 0 < D) :
    StrictMono (phaseNode D) :=
  strictMono_nat_of_lt_succ (fun k => phase_node_lt_succ D k hD)

end Zeta23.Step4Compression.Native.ThetaPrimeBands
