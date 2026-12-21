/-
Source port from openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original: lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Definitions.lean
License: Apache-2.0; see research/round8-native-20261214/continuation/UPSTREAM_WINDOW_LICENSE.
Modified for the Zeta23 native host: namespace/import paths and module visibility syntax.
The independent matrix mask is included from Clock/Window/API.lean; unrelated template and criterion APIs are omitted.
No upstream endpoint, external object, or asserted law instance is imported.
-/

import Zeta23.Step4Compression.Native.TensorComparison.Digits.Windows.Series
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# Factorization algorithm and template terms

This file defines:
* The Newton iteration `iterate` computing the two inverse factors at a speed threshold.
* Inverse factors `fast` and `slow` as series (the limits of this iteration).
* The window series at a speed interval and `insertWindow`, the expression for one extra
  slot, with that slot projected to fast blocks (important for peeling).

We define the algorithm even for noncommuting letters (but the validity statements later
will only be for commuting letters).
-/

noncomputable section

namespace Zeta23.Step4Compression.Native.TensorComparison.Digits.Window

variable {C R : Type*} [Ring R]

open Classical in
/-- Keep selected blocks: row is destination, column is source. -/
def mask (p : C → C → Prop) : Matrix C C R →+ Matrix C C R where
  toFun M := Matrix.of fun i j => if p i j then M i j else 0
  map_zero' := by ext; simp
  map_add' := by intro M N; ext; simp; split <;> simp

open Classical in
theorem mask_apply (p : C → C → Prop) (M : Matrix C C R) (i j : C) :
    mask p M i j = if p i j then M i j else 0 := rfl

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

/-- Which range of speeds. -/
inductive Side
  | fast
  | slow

/-- Displacement `d` in the specified range, with degree `n`. -/
def Side.allows : Side → (u : ℝ) → (n : ℕ) → (d : ℝ) → Prop
  | .fast, u, n, d => n * u ≤ d
  | .slow, u, n, d => d < n * u

/-- Keep the blocks on one side of the speed threshold `u`, counting `n` extra slots
(used with `n` zero or one). -/
def cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : Ser →+ Ser where
  toFun f := ofCoeff fun s =>
    mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem coeff_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) (s : Multiset α) :
    coeff s (cut side t u n f) =
      mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f) :=
  rfl

variable (t : C → ℝ)

/-- Iterates approximating the pair `(fast, slow)` using only masks, sums/differences,
products and the polarized exponential. After `n` steps coefficients through degree
`2^n - 1` are correct.
-/
def iterate (u : ℝ) (T : α → Mat) : ℕ → Ser × Ser
  | 0 => (1, 1)
  | n + 1 =>
    let v := iterate u T n
    let err := v.1 * expo T * v.2 - 1
    ((1 - cut .fast t u 0 err) * v.1,
      v.2 * (1 - cut .slow t u 0 err))

theorem coeff_iterate_empty (u : ℝ) (T : α → Mat) (n : ℕ) :
    coeff 0 (iterate t u T n).1 = 1 ∧ coeff 0 (iterate t u T n).2 = 1 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, coeff_cut, ih]

/-- Inverse fast factor at speed threshold `u`. -/
def fast (u : ℝ) (T : α → Mat) : Ser :=
  ofCoeff fun s => coeff s (iterate t u T s.card).1

/-- Inverse slow factor at speed threshold `u`. -/
def slow (u : ℝ) (T : α → Mat) : Ser :=
  ofCoeff fun s => coeff s (iterate t u T s.card).2

/-- Window series at two thresholds `a,b`. -/
def window (a b : ℝ) (T : α → Mat) : Ser :=
  fast t a T * expo T * slow t b T

/-- Intermediate expression for the slot-insertion formula `insertWindow`,
with a constant matrix of degree one. -/
def mark (u : ℝ) (T : α → Mat) (L : Mat) : Ser :=
  cut .fast t u 1 (fast t u T * expo T * const L * slow t u T)

/-- Formula for inserting a slot into the window, using only blocks of that letter of
displacement `≥ a`. -/
def insertWindow (a b : ℝ) (T : α → Mat) (x : α) : Ser :=
  let L := mask (fun i j => a ≤ t i - t j) (T x)
  window t a b T * mark t b T L - mark t a T L * window t a b T


end Zeta23.Step4Compression.Native.TensorComparison.Digits.Window

