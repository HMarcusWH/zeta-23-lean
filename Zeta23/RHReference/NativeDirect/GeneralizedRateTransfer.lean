import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted-to-literal power-window transfer

The growth and envelope hypotheses share one displacement exponent. The
weighted observation rate and the literal evaluation scale are independent.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace Zeta23.RHReference.NativeDirect

/-- The growth comparison bounds the common displacement at one horizon. -/
theorem displacement_power_le_of_growth_at
    {Y e a r ε : ℝ} (hY : 2 ≤ Y) (he : 0 ≤ e) (hr : 0 < r)
    (hcase : a ≤ ε ∨ Y ^ (r * (a - ε)) ≤ e) :
    Y ^ a ≤ Y ^ ε * (1 + e) ^ (1 / r) := by
  rcases hcase with hsmall | hE
  · have hroot : 1 ≤ (1 + e) ^ (1 / r) := Real.one_le_rpow (by linarith) (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hsmall).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) hroot)
  · have hYpos : 0 < Y := by linarith
    have hroot : Y ^ (a - ε) ≤ (1 + e) ^ (1 / r) := by
      calc
        Y ^ (a - ε) = (Y ^ (r * (a - ε))) ^ (1 / r) := by
          rw [← Real.rpow_mul hYpos.le]
          congr 1
          field_simp
        _ ≤ (1 + e) ^ (1 / r) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    calc
      Y ^ a = Y ^ ε * Y ^ (a - ε) := by
        rw [← Real.rpow_add hYpos, show ε + (a - ε) = a by ring]
      _ ≤ Y ^ ε * (1 + e) ^ (1 / r) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)

/-- One fixed index bounds the displacement power throughout a tail. -/
theorem eventually_displacement_power_bound
    {ι : Type*} {Allowed : ι → Prop} {E : ι → ℝ → ℝ} {a r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hchoice : ∃ d, Allowed d)
    (hnonneg : ∀ d, Allowed d → ∀ Y, 2 ≤ Y → 0 ≤ E d Y)
    (hgrowth : ∀ {h : ℝ}, 0 < h → h < r * a →
      ∃ d, Allowed d ∧ ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ E d Y) :
    ∃ d, Allowed d ∧ ∀ᶠ Y : ℝ in atTop, Y ^ a ≤ Y ^ ε * (1 + E d Y) ^ (1 / r) := by
  by_cases hsmall : a ≤ ε
  · obtain ⟨d, hd⟩ := hchoice
    refine ⟨d, hd, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
    exact displacement_power_le_of_growth_at hY (hnonneg d hd Y hY) hr (Or.inl hsmall)
  · have hgap : 0 < a - ε := sub_pos.mpr (lt_of_not_ge hsmall)
    have hbelow : r * (a - ε) < r * a :=
      mul_lt_mul_of_pos_left (sub_lt_self _ hε) hr
    obtain ⟨d, hd, htail⟩ := hgrowth (mul_pos hr hgap) hbelow
    refine ⟨d, hd, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ), htail] with Y hY hE
    exact displacement_power_le_of_growth_at hY (hnonneg d hd Y hY) hr (Or.inr hE)

/-- Evaluate any envelope controlled by the common displacement at every
scale (Y^u) with (u ≥ 1), using the single weighted observation at (Y). -/
theorem abs_rate_transfer_of_displacement_power
    {F : ℝ → ℝ} {Y e a b r ε K : ℝ}
    (hY : 2 ≤ Y) (he : 0 ≤ e) (hK : 0 ≤ K)
    (henvelope : ∀ x, 2 ≤ x → |F x| ≤ K * x ^ (b + a))
    (hscalar : Y ^ a ≤ Y ^ ε * (1 + e) ^ (1 / r)) :
    ∀ u : ℝ, 1 ≤ u → |F (Y ^ u)| ≤ K * Y ^ (u * (b + ε)) * (1 + e) ^ (u / r) := by
  intro u hu
  have hYpos : 0 < Y := by linarith
  have hYone : 1 ≤ Y := by linarith
  have hscale : 2 ≤ Y ^ u := hY.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hYone hu)
  have hgain : Y ^ (a * u) ≤ Y ^ (ε * u) * (1 + e) ^ (u / r) := by
    calc
      Y ^ (a * u) = (Y ^ a) ^ u := Real.rpow_mul hYpos.le _ _
      _ ≤ (Y ^ ε * (1 + e) ^ (1 / r)) ^ u :=
        Real.rpow_le_rpow (by positivity) hscalar (by linarith)
      _ = Y ^ (ε * u) * (1 + e) ^ (u / r) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hYpos.le,
          ← Real.rpow_mul (by positivity : 0 ≤ 1 + e)]
        rw [show (1 / r) * u = u / r by ring]
  calc
    |F (Y ^ u)| ≤ K * (Y ^ u) ^ (b + a) := henvelope _ hscale
    _ = K * Y ^ (u * b) * Y ^ (a * u) := by
      rw [← Real.rpow_mul hYpos.le, show u * (b + a) = u * b + a * u by ring,
        Real.rpow_add hYpos, mul_assoc]
    _ ≤ K * Y ^ (u * b) * (Y ^ (ε * u) * (1 + e) ^ (u / r)) :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    _ = K * Y ^ (u * (b + ε)) * (1 + e) ^ (u / r) := by
      rw [← mul_assoc (K * Y ^ (u * b)), mul_assoc K (Y ^ (u * b)),
        ← Real.rpow_add hYpos]
      rw [show u * b + ε * u = u * (b + ε) by ring]

/-- The growth hypothesis chooses the index before the horizon and before all
evaluation points. The same tail works at every power scale. -/
theorem exists_eventually_abs_rate_transfer
    {ι : Type*} {Allowed : ι → Prop} {E : ι → ℝ → ℝ} {F : ℝ → ℝ} {a b r ε K : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hK : 0 ≤ K) (hchoice : ∃ d, Allowed d)
    (hnonneg : ∀ d, Allowed d → ∀ Y, 2 ≤ Y → 0 ≤ E d Y)
    (henvelope : ∀ x, 2 ≤ x → |F x| ≤ K * x ^ (b + a))
    (hgrowth : ∀ {h : ℝ}, 0 < h → h < r * a →
      ∃ d, Allowed d ∧ ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ E d Y) :
    ∃ d, Allowed d ∧ ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
      |F (Y ^ u)| ≤ K * Y ^ (u * (b + ε)) * (1 + E d Y) ^ (u / r) := by
  obtain ⟨d, hd, hscalar⟩ := eventually_displacement_power_bound hr hε hchoice hnonneg hgrowth
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hscalar] with Y hY h
  exact abs_rate_transfer_of_displacement_power hY (hnonneg d hd Y hY) hK henvelope h

/-- At the observation horizon, raise the absolute rate transfer to the
positive observation rate. -/
theorem abs_power_le_of_abs_rate_transfer
    {F : ℝ → ℝ} {Y e r K b ε : ℝ}
    (hY : 2 ≤ Y) (he : 0 ≤ e) (hr : 0 < r) (hK : 0 ≤ K)
    (hbound : |F Y| ≤ K * Y ^ (b + ε) * (1 + e) ^ (1 / r)) :
    |F Y| ^ r ≤ K ^ r * Y ^ (r * (b + ε)) * (1 + e) := by
  have hYpos : 0 < Y := by linarith
  calc
    |F Y| ^ r ≤ (K * Y ^ (b + ε) * (1 + e) ^ (1 / r)) ^ r :=
      Real.rpow_le_rpow (abs_nonneg _) hbound hr.le
    _ = K ^ r * Y ^ (r * (b + ε)) * (1 + e) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hK (by positivity),
        ← Real.rpow_mul hYpos.le, ← Real.rpow_mul (by positivity : 0 ≤ 1 + e),
        show (1 / r) * r = 1 by field_simp, Real.rpow_one, mul_comm (b + ε) r]

/-- An energy upper bound at the same horizon controls the entire literal
evaluation interval. The observation rate is (r) and the evaluation scale
is (U). Taking (r=pλ) and (U=λ) gives the exponent (1/p). -/
theorem abs_upper_on_power_window_of_rate_transfer
    {F : ℝ → ℝ} {Y e K b r ε κ C U : ℝ}
    (hY : 2 ≤ Y) (hr : 0 < r) (_hU : 1 ≤ U)
    (hK : 0 ≤ K) (he : 0 ≤ e) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (htransfer : ∀ u : ℝ, 1 ≤ u →
      |F (Y ^ u)| ≤ K * Y ^ (u * (b + ε)) * (1 + e) ^ (u / r))
    (hupper : e ≤ C * Y ^ κ) :
    ∀ x ∈ Set.Icc Y (Y ^ U), |F x| ≤ K * (1 + C) ^ (U / r) * x ^ (b + ε + κ / r) := by
  intro x hx
  have hYone : 1 < Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hxpos : 0 < x := hYpos.trans_le hx.1
  let u := Real.log x / Real.log Y
  have hrepr : Y ^ u = x := by
    rw [Real.rpow_def_of_pos hYpos, show Real.log Y * u = Real.log x by
      dsimp [u]
      field_simp [(Real.log_pos hYone).ne'], Real.exp_log hxpos]
  have hu : 1 ≤ u := (Real.rpow_le_rpow_left_iff hYone).mp (by simpa [hrepr] using hx.1)
  have huU : u ≤ U := (Real.rpow_le_rpow_left_iff hYone).mp (by simpa [hrepr] using hx.2)
  have hrate : 0 ≤ u / r := div_nonneg (by linarith) hr.le
  have hbase : 1 + e ≤ (1 + C) * Y ^ κ := by
    have hpower : 1 ≤ Y ^ κ := Real.one_le_rpow hYone.le hκ
    rw [add_mul, one_mul]
    exact add_le_add hpower hupper
  have henergy : (1 + e) ^ (u / r) ≤ (1 + C) ^ (U / r) * Y ^ (u * (κ / r)) := by
    calc
      (1 + e) ^ (u / r) ≤ ((1 + C) * Y ^ κ) ^ (u / r) :=
        Real.rpow_le_rpow (by positivity) hbase hrate
      _ = (1 + C) ^ (u / r) * Y ^ (u * (κ / r)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hYpos.le]
        rw [show κ * (u / r) = u * (κ / r) by ring]
      _ ≤ (1 + C) ^ (U / r) * Y ^ (u * (κ / r)) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (div_le_div_of_nonneg_right huU hr.le))
          (by positivity)
  calc
    |F x| = |F (Y ^ u)| := by rw [hrepr]
    _ ≤ K * Y ^ (u * (b + ε)) * (1 + e) ^ (u / r) := htransfer u hu
    _ ≤ K * Y ^ (u * (b + ε)) * ((1 + C) ^ (U / r) * Y ^ (u * (κ / r))) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = K * (1 + C) ^ (U / r) * x ^ (b + ε + κ / r) := by
      rw [← hrepr, ← Real.rpow_mul hYpos.le,
        show u * (b + ε + κ / r) = u * (b + ε) + u * (κ / r) by ring,
        Real.rpow_add hYpos]
      ring

/-- Choose a cofinal energy witness beyond the eventual rate and amplitude
thresholds. Its entire window then has coefficient one. -/
theorem cofinal_abs_upper_windows_of_rate_transfer
    {F E : ℝ → ℝ} {K b r ε κ C U t : ℝ}
    (hr : 0 < r) (hU : 1 ≤ U) (hK : 0 ≤ K) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (ht : ε + κ / r < t) (hnonneg : ∀ Y, 2 ≤ Y → 0 ≤ E Y)
    (htransfer : ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
      |F (Y ^ u)| ≤ K * Y ^ (u * (b + ε)) * (1 + E Y) ^ (u / r))
    (hupper : ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ E Y ≤ C * Y ^ κ) :
    ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ U), |F x| ≤ x ^ (b + t) := by
  let A := K * (1 + C) ^ (U / r)
  have hgap : 0 < t - (ε + κ / r) := sub_pos.mpr ht
  obtain ⟨X, hX⟩ := eventually_atTop.mp htransfer
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hgap).eventually_ge_atTop A)
  intro B
  obtain ⟨Y, hY, hE⟩ := hupper (max B (max X Z))
  have hYB : max B (max X Z) ≤ Y := (le_max_left _ _).trans hY
  have hYX : X ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hYB)
  have hYZ : Z ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hYB)
  have hYtwo : 2 ≤ Y := (le_max_right _ _).trans hY
  refine ⟨Y, max_le ((le_max_left _ _).trans hYB) hYtwo, ?_⟩
  intro x hx
  have hxpos : 0 < x := by linarith [hx.1]
  have hbound := abs_upper_on_power_window_of_rate_transfer hYtwo hr hU hK
    (hnonneg Y hYtwo) hC hκ (hX Y hYX) hE x hx
  calc
    |F x| ≤ A * x ^ (b + ε + κ / r) := hbound
    _ ≤ x ^ (t - (ε + κ / r)) * x ^ (b + ε + κ / r) :=
      mul_le_mul_of_nonneg_right (hZ x (hYZ.trans hx.1)) (by positivity)
    _ = x ^ (b + t) := by
      rw [← Real.rpow_add hxpos, show t - (ε + κ / r) + (b + ε + κ / r) = b + t by ring]

end Zeta23.RHReference.NativeDirect
