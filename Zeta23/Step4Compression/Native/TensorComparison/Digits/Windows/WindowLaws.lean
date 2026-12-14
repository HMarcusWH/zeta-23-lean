import Zeta23.Step4Compression.Native.TensorComparison.Digits.Windows.Cancellation

/-!
# Actual window support, refinement and single-slot cancellation

These are native consequences of the explicitly constructed polarized
matrix windows. The slope uses signed displacement from source to
destination. Input letters commute; their displacement cuts need not.
-/

noncomputable section

namespace Zeta23.Step4Compression.Native.TensorComparison.Digits.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]
variable (t : C → ℝ) (T : α → Matrix C C R)

theorem window_self (a : ℝ) : window t a a T = 1 := by
  rw [window_eq_fast, fast_mul_fastFactor]

/-- Refining the interval gives the ordered product: the fastest window acts first. -/
theorem window_refine (a b c : ℝ) :
    window t a c T = window t a b T * window t b c T := by
  simp only [window_eq_fast]
  calc
    fast t a T * fastFactor t c T =
        fast t a T * (fastFactor t b T * fast t b T) * fastFactor t c T := by
      rw [fastFactor_mul_fast, mul_one]
    _ = (fast t a T * fastFactor t b T) *
        (fast t b T * fastFactor t c T) := by simp only [mul_assoc]

variable {t T} {a b : ℝ} {n : ℕ}

theorem OnSide.fast_mono {f : Series α (Matrix C C R)}
    (hf : OnSide .fast t b n f) (hab : a ≤ b) : OnSide .fast t a n f := by
  intro s i j hij
  rcases hf s i j hij with h | h
  · left
    change ((s.card + n : ℕ) : ℝ) * b ≤ t i - t j at h
    change ((s.card + n : ℕ) : ℝ) * a ≤ t i - t j
    exact (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)).trans h
  · exact Or.inr h

theorem OnSide.slow_mono {f : Series α (Matrix C C R)}
    (hf : OnSide .slow t a n f) (hab : a ≤ b) : OnSide .slow t b n f := by
  intro s i j hij
  rcases hf s i j hij with h | h
  · left
    change t i - t j < ((s.card + n : ℕ) : ℝ) * a at h
    change t i - t j < ((s.card + n : ℕ) : ℝ) * b
    exact h.trans_le (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))
  · exact Or.inr h

variable (t T)

theorem onSide_window_fast (hab : a ≤ b) :
    OnSide .fast t a 0 (window t a b T) := by
  rw [window_eq_fast]
  exact (onSide_fast t a T).mul_left ((onSide_fastFactor t b T).fast_mono hab)

theorem onSide_window_slow (hab : a ≤ b) :
    OnSide .slow t b 0 (window t a b T) := by
  rw [window_eq_slow]
  exact ((onSide_slowFactor t a T).slow_mono hab).mul_left (onSide_slow t b T)

/-- Every nonzero positive-degree window block has slope in `[a,b)`. -/
theorem window_block_slope (hab : a ≤ b) (s : Multiset α) (hs : s.card ≠ 0)
    {i j : C} (hij : coeff s (window t a b T) i j ≠ 0) :
    (s.card : ℝ) * a ≤ t i - t j ∧ t i - t j < (s.card : ℝ) * b := by
  have hf := allows_of_mem_slope ((onSide_window_fast t T hab) s)
    (by simpa using hs) hij
  have hl := allows_of_mem_slope ((onSide_window_slow t T hab) s)
    (by simpa using hs) hij
  simpa [Side.allows] using And.intro hf hl

/-- A marked slot entirely below the window cancels, regardless of the other slots. -/
theorem window_slot_zero_of_below (hc : ∀ x y, Commute (T x) (T y))
    (hab : a ≤ b) (x : α)
    (h : ∀ i j, T x i j ≠ 0 → t i - t j < a) :
    D x (window t a b T) = 0 := by
  have hm : mask (fun i j => a ≤ t i - t j) (T x) = 0 := by
    ext i j
    rw [mask_apply]
    split_ifs with hcut
    · by_contra hne
      exact (not_lt_of_ge hcut) (h i j hne)
    · rfl
  have ha : X t a T (T x) = 0 := by
    rw [← X_mask t T (le_refl a) (T x), hm, map_zero]
  have hb : X t b T (T x) = 0 := by
    rw [← X_mask t T hab (T x), hm, map_zero]
  rw [D_window_fast t a b hc x, ha, hb]
  simp

/-- A marked slot entirely above the window cancels, regardless of the other slots. -/
theorem window_slot_zero_of_above (hc : ∀ x y, Commute (T x) (T y))
    (hab : a ≤ b) (x : α)
    (h : ∀ i j, T x i j ≠ 0 → b ≤ t i - t j) :
    D x (window t a b T) = 0 := by
  have hm : mask (fun i j => t i - t j < b) (T x) = 0 := by
    ext i j
    rw [mask_apply]
    split_ifs with hcut
    · by_contra hne
      exact (not_lt_of_ge (h i j hne)) hcut
    · rfl
  have ha : Y t a T (T x) = 0 := by
    rw [← Y_mask t T hab (T x), hm, map_zero]
  have hb : Y t b T (T x) = 0 := by
    rw [← Y_mask t T (le_refl b) (T x), hm, map_zero]
  rw [D_window_slow t a b hc x, ha, hb]
  simp

theorem window_coeff_zero_of_below (hc : ∀ x y, Commute (T x) (T y))
    (hab : a ≤ b) (x : α)
    (h : ∀ i j, T x i j ≠ 0 → t i - t j < a) (s : Multiset α) :
    coeff (x ::ₘ s) (window t a b T) = 0 := by
  rw [← coeff_D, window_slot_zero_of_below t T hc hab x h, map_zero]

theorem window_coeff_zero_of_above (hc : ∀ x y, Commute (T x) (T y))
    (hab : a ≤ b) (x : α)
    (h : ∀ i j, T x i j ≠ 0 → b ≤ t i - t j) (s : Multiset α) :
    coeff (x ::ₘ s) (window t a b T) = 0 := by
  rw [← coeff_D, window_slot_zero_of_above t T hc hab x h, map_zero]

end Zeta23.Step4Compression.Native.TensorComparison.Digits.Window
