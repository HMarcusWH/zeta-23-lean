import Zeta23.Step4Compression.Native.TensorComparison.Digits.Windows.WindowLaws

/- Independent consumers of the frozen universal window contract. Input
   matrices may live over a noncommutative ring; the required commutation
   assumption is stated only for the input letters, never the cut matrices.
   Every real time map and every multiset of slots is quantified. -/

noncomputable section
open Zeta23.Step4Compression.Native.TensorComparison.Digits.Window
open Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.Series

namespace Round8ContinuationWindowsExpected

section SeriesContract
variable {R α : Type*} [Ring R]
example : Series α R = (Multiset α → R) := rfl
example (s : Multiset α) (f g : Series α R) :
    coeff s (f * g) = (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum := rfl
example (x : α) (s : Multiset α) (f : Series α R) :
    coeff s (D x f) = coeff (x ::ₘ s) f := rfl

def E_product_rule : Prop := ∀ (x : α) (f g : Series α R),
  D x (f * g) = D x f * g + f * D x g
example : E_product_rule (R := R) (α := α) := D_mul

def E_exponential : Prop := ∀ T : α → R, (∀ x y, Commute (T x) (T y)) →
  ∀ x : α, D x (expo T) = expo T * const (T x)
example : E_exponential (R := R) (α := α) := fun _ hc x => D_expo hc x
end SeriesContract

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]
variable (t : C → ℝ) (T : α → Matrix C C R)

example (u : ℝ) (s : Multiset α) :
    coeff s (fast t u T) = coeff s (iterate t u T s.card).1 := rfl
example (u : ℝ) (s : Multiset α) :
    coeff s (slow t u T) = coeff s (iterate t u T s.card).2 := rfl
example (a b : ℝ) : window t a b T = fast t a T * expo T * slow t b T := rfl

def E_empty_iteration : Prop := ∀ (u : ℝ) (n : ℕ),
  coeff 0 (iterate t u T n).1 = 1 ∧ coeff 0 (iterate t u T n).2 = 1
example : E_empty_iteration t T := fun u n => coeff_iterate_empty t u T n

def E_stabilization : Prop := ∀ (u : ℝ) (n : ℕ) (s : Multiset α), s.card < 2 ^ n →
  coeff s (iterate t u T n).1 = coeff s (fast t u T) ∧
  coeff s (iterate t u T n).2 = coeff s (slow t u T)
example : E_stabilization t T := fun u => coeff_iterate t u T

def E_sandwich : Prop := ∀ u : ℝ, fast t u T * expo T * slow t u T = 1
example : E_sandwich t T := fun u => sandwich t u T

def E_factorization : Prop := ∀ u : ℝ, expo T = fastFactor t u T * slowFactor t u T
example : E_factorization t T := fun u => factorization t u T

def E_fast_support : Prop := ∀ u : ℝ, OnSide .fast t u 0 (fast t u T)
example : E_fast_support t T := fun u => onSide_fast t u T
def E_slow_support : Prop := ∀ u : ℝ, OnSide .slow t u 0 (slow t u T)
example : E_slow_support t T := fun u => onSide_slow t u T
def E_fast_factor_support : Prop := ∀ u : ℝ, OnSide .fast t u 0 (fastFactor t u T)
example : E_fast_factor_support t T := fun u => onSide_fastFactor t u T
def E_slow_factor_support : Prop := ∀ u : ℝ, OnSide .slow t u 0 (slowFactor t u T)
example : E_slow_factor_support t T := fun u => onSide_slowFactor t u T

def E_X_mask : Prop := ∀ (a u : ℝ), a ≤ u → ∀ L : Matrix C C R,
  X t u T (mask (fun i j => a ≤ t i - t j) L) = X t u T L
example : E_X_mask t T := fun _ _ h L => X_mask t T h L

def E_Y_mask : Prop := ∀ (u b : ℝ), u ≤ b → ∀ L : Matrix C C R,
  Y t u T (mask (fun i j => t i - t j < b) L) = Y t u T L
example : E_Y_mask t T := fun _ _ h L => Y_mask t T h L

def E_fast_derivative : Prop := ∀ a b : ℝ, (∀ x y, Commute (T x) (T y)) → ∀ x : α,
  D x (window t a b T) =
    window t a b T * X t b T (T x) - X t a T (T x) * window t a b T
example : E_fast_derivative t T := fun a b hc x => D_window_fast t a b hc x

def E_slow_derivative : Prop := ∀ a b : ℝ, (∀ x y, Commute (T x) (T y)) → ∀ x : α,
  D x (window t a b T) =
    Y t a T (T x) * window t a b T - window t a b T * Y t b T (T x)
example : E_slow_derivative t T := fun a b hc x => D_window_slow t a b hc x

def E_insertion : Prop := ∀ a b : ℝ, (∀ x y, Commute (T x) (T y)) →
  ∀ x : α, a ≤ b → insertWindow t a b T x = D x (window t a b T)
example : E_insertion t T := fun _ _ hc x hab => insertWindow_eq t hc x hab

def E_self : Prop := ∀ a : ℝ, window t a a T = 1
example : E_self t T := window_self t T
def E_refine : Prop := ∀ a b c : ℝ,
  window t a c T = window t a b T * window t b c T
example : E_refine t T := window_refine t T

def E_signed_slope : Prop := ∀ a b : ℝ, a ≤ b → ∀ s : Multiset α, s.card ≠ 0 →
  ∀ i j : C, coeff s (window t a b T) i j ≠ 0 →
  (s.card : ℝ) * a ≤ t i - t j ∧ t i - t j < (s.card : ℝ) * b
example : E_signed_slope t T := fun _ _ hab s hs _ _ hij =>
  window_block_slope t T hab s hs hij

def E_below : Prop := ∀ a b : ℝ, (∀ x y, Commute (T x) (T y)) → a ≤ b →
  ∀ x : α, (∀ i j, T x i j ≠ 0 → t i - t j < a) → D x (window t a b T) = 0
example : E_below t T := fun _ _ hc hab x h => window_slot_zero_of_below t T hc hab x h

def E_above : Prop := ∀ a b : ℝ, (∀ x y, Commute (T x) (T y)) → a ≤ b →
  ∀ x : α, (∀ i j, T x i j ≠ 0 → b ≤ t i - t j) → D x (window t a b T) = 0
example : E_above t T := fun _ _ hc hab x h => window_slot_zero_of_above t T hc hab x h

def E_below_coeff : Prop := ∀ a b : ℝ, (∀ x y, Commute (T x) (T y)) → a ≤ b →
  ∀ x : α, (∀ i j, T x i j ≠ 0 → t i - t j < a) → ∀ s : Multiset α,
  coeff (x ::ₘ s) (window t a b T) = 0
example : E_below_coeff t T := fun _ _ hc hab x h s =>
  window_coeff_zero_of_below t T hc hab x h s

def E_above_coeff : Prop := ∀ a b : ℝ, (∀ x y, Commute (T x) (T y)) → a ≤ b →
  ∀ x : α, (∀ i j, T x i j ≠ 0 → b ≤ t i - t j) → ∀ s : Multiset α,
  coeff (x ::ₘ s) (window t a b T) = 0
example : E_above_coeff t T := fun _ _ hc hab x h s =>
  window_coeff_zero_of_above t T hc hab x h s

#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.Series.D_mul
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.Series.D_expo
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.coeff_iterate
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.coeff_iterate_empty
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.sandwich
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.factorization
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.onSide_fast
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.onSide_slow
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.onSide_fastFactor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.onSide_slowFactor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.X_mask
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.Y_mask
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.D_window_fast
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.D_window_slow
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.insertWindow_eq
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.window_self
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.window_refine
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.window_block_slope
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.window_slot_zero_of_below
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.window_slot_zero_of_above
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.window_coeff_zero_of_below
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Digits.Window.window_coeff_zero_of_above

end Round8ContinuationWindowsExpected
