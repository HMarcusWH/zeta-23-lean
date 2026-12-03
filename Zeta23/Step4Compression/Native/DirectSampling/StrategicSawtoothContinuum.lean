import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open Finset MeasureTheory
open scoped BigOperators

namespace Zeta23.Step4Compression.Native.DirectSampling

/-- Continuum floor contribution to the finite ST2–ST3 comparison.
The cofactor sum keeps the exact real cutoff and works at any positive lower endpoint. -/
theorem integral_floor_div_eq_cofactor {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    (∫ u in y..x, (⌊x / u⌋₊ : ℝ)) =
      ∑ j ∈ Ioc 0 ⌊x / y⌋₊, (x / (j : ℝ) - y) := by
  let js := Ioc 0 ⌊x / y⌋₊
  let layer (j : ℕ) := (Set.Ioc y (x / (j : ℝ))).indicator (fun _ : ℝ => (1 : ℝ))
  have hx : 0 ≤ x := hy.le.trans hyx
  have layer_integrable (j : ℕ) :
      Integrable (layer j) (volume.restrict (Set.Ioc y x)) :=
    (integrable_const 1).indicator measurableSet_Ioc
  rw [intervalIntegral.integral_of_le hyx]
  change (∫ u in Set.Ioc y x, (⌊x / u⌋₊ : ℝ)) = ∑ j ∈ js, (x / (j : ℝ) - y)
  calc
    _ = ∫ u in Set.Ioc y x, ∑ j ∈ js, layer j u := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hu0 : 0 < u := hy.trans hu.1
      have hu_le : ⌊x / u⌋₊ ≤ ⌊x / y⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_left hx hy hu.1.le)
      have hf : js.filter (fun (j : ℕ) => u ∈ Set.Ioc y (x / (j : ℝ))) = Ioc 0 ⌊x / u⌋₊ := by
        ext j
        simp only [js, mem_filter, mem_Ioc, Set.mem_Ioc, hu.1, true_and]
        constructor
        · rintro ⟨⟨hj0, _⟩, hj⟩
          refine ⟨hj0, (Nat.le_floor_iff (div_nonneg hx hu0.le)).2 ?_⟩
          rw [le_div_iff₀ hu0, mul_comm]
          exact (le_div_iff₀ (Nat.cast_pos.mpr hj0)).mp hj
        · rintro ⟨hj0, hj⟩
          refine ⟨⟨hj0, hj.trans hu_le⟩, ?_⟩
          rw [le_div_iff₀ (Nat.cast_pos.mpr hj0), mul_comm]
          exact (le_div_iff₀ hu0).mp ((Nat.le_floor_iff (div_nonneg hx hu0.le)).mp hj)
      simp [layer, Set.indicator]
      simpa only [Set.mem_Ioc, Nat.card_Ioc, Nat.sub_zero] using (congrArg Finset.card hf).symm
    _ = ∑ j ∈ js, ∫ u in Set.Ioc y x, layer j u :=
      integral_finsetSum js (fun j _ => layer_integrable j)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      have hj1 : 1 ≤ j := (mem_Ioc.mp hj).1
      have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hj).1
      have ht : Set.Ioc y (x / (j : ℝ)) ⊆ Set.Ioc y x :=
        Set.Ioc_subset_Ioc_right (div_le_self hx (by exact_mod_cast hj1))
      have hlen : y ≤ x / (j : ℝ) := by
        rw [le_div_iff₀ hjpos, mul_comm, ← le_div_iff₀ hy]
        exact (Nat.le_floor_iff (div_nonneg hx hy.le)).mp (mem_Ioc.mp hj).2
      dsimp only [layer]
      rw [integral_indicator_const (1 : ℝ) measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr ht, Real.volume_real_Ioc_of_le hlen, smul_eq_mul, mul_one]

/-- At the lower endpoint 1 the continuum floor contribution is the harmonic sum
in the ST2 factorial comparison. -/
theorem integral_floor_div_eq_harmonic {x : ℝ} (hx : 1 ≤ x) :
    (∫ u in (1 : ℝ)..x, (⌊x / u⌋₊ : ℝ)) =
      x * (∑ j ∈ Ioc 0 ⌊x⌋₊, (j : ℝ)⁻¹) - (⌊x⌋₊ : ℝ) := by
  rw [integral_floor_div_eq_cofactor zero_lt_one hx, div_one, sum_sub_distrib, mul_sum]
  simp [div_eq_mul_inv]

end Zeta23.Step4Compression.Native.DirectSampling
