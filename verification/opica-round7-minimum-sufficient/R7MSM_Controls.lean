import R7Prop_MSM_canary_composed

/-! Exact synthetic controls, not statements about prime discrepancy. -/
namespace OPICAMSM.Controls

theorem supplier : ∃ d : ℕ, d = 0 := ⟨0,rfl⟩
theorem consumer : (∃ d : ℕ, d = 0) → ∃ d : ℕ, ∀ B : ℕ, d = 0 ∧ B ≤ B := by
  rintro ⟨d,hd⟩
  exact ⟨d, fun B => ⟨hd, le_rfl⟩⟩
theorem composed : ∃ d : ℕ, ∀ B : ℕ, d = 0 ∧ B ≤ B := consumer supplier

theorem moving_horizon : ∀ B : ℕ, ∃ d : ℕ, B < d := fun B => ⟨B+1, Nat.lt_succ_self B⟩
theorem no_fixed_horizon : ¬ ∃ d : ℕ, ∀ B : ℕ, B < d := by
  rintro ⟨d,h⟩
  exact (lt_irrefl d) (h d)

theorem signed_cancel : (1:ℝ) + (-1) = 0 ∧ 0 < max (1:ℝ) 0 ^ 2 + max (-1:ℝ) 0 ^ 2 := by norm_num

theorem moving_constant : ∀ Y : ℕ, ∃ C : ℕ, Y ≤ C := fun Y => ⟨Y,le_rfl⟩
theorem no_fixed_constant : ¬ ∃ C : ℕ, ∀ Y : ℕ, Y ≤ C := by
  rintro ⟨C,h⟩
  exact (Nat.not_succ_le_self C) (h (C+1))

theorem fixed_product_spread (B : ℝ) : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x*y=1 ∧ B<x := by
  let x := max B 1 + 1
  have hx : 0 < x := by dsimp [x]; linarith [le_max_right B (1:ℝ)]
  refine ⟨x,x⁻¹,hx,inv_pos.mpr hx,?_ ,?_⟩
  · field_simp
  · dsimp [x]; linarith [le_max_left B (1:ℝ)]

end OPICAMSM.Controls
