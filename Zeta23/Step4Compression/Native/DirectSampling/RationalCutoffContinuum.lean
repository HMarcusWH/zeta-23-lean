import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! The exact continuum-center exchange in Rational Prime Height Comparison,
RH2, §3. The represented Mertens prefix keeps every signed Möbius weight. -/

noncomputable section

open Finset MeasureTheory
open scoped BigOperators

namespace Zeta23.Step4Compression.Native.DirectSampling

/-- Integrating the actual finite Möbius prefix over the positive cutoff
interval gives the exact finite cofactor-length center. -/
theorem rh2_continuum_center_exchange (x y : ℝ) (hy : 0 < y) (hyx : y ≤ x) :
    (∫ u in y..x, ∑ n ∈ Icc 1 ⌊x / u⌋₊, (ArithmeticFunction.moebius n : ℝ)) =
      ∑ n ∈ Icc 1 ⌊x / y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (x / (n : ℝ) - y) := by
  let S := Icc 1 ⌊x / y⌋₊
  let layer (n : ℕ) := (Set.Ioc y (x / (n : ℝ))).indicator
    (fun _ : ℝ => (ArithmeticFunction.moebius n : ℝ))
  have hx := hy.le.trans hyx
  have integrable_layer (n : ℕ) : Integrable (layer n) (volume.restrict (Set.Ioc y x)) :=
    (integrable_const _).indicator measurableSet_Ioc
  rw [intervalIntegral.integral_of_le hyx]
  change (∫ u in Set.Ioc y x, ∑ n ∈ Icc 1 ⌊x / u⌋₊, (ArithmeticFunction.moebius n : ℝ)) =
    ∑ n ∈ S, (ArithmeticFunction.moebius n : ℝ) * (x / (n : ℝ) - y)
  calc
    _ = ∫ u in Set.Ioc y x, ∑ n ∈ S, layer n u := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hu0 := hy.trans hu.1
      have hu_le := Nat.floor_mono (div_le_div_of_nonneg_left hx hy hu.1.le)
      have hf : S.filter (fun n : ℕ => u ∈ Set.Ioc y (x / (n : ℝ))) =
          Icc 1 ⌊x / u⌋₊ := by
        ext n
        simp only [S, mem_filter, mem_Icc, Set.mem_Ioc, hu.1, true_and]
        constructor
        · rintro ⟨⟨hn, _⟩, h⟩
          refine ⟨hn, (Nat.le_floor_iff (div_nonneg hx hu0.le)).mpr ?_⟩
          rw [le_div_iff₀ hu0, mul_comm]
          exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp h
        · rintro ⟨hn, h⟩
          refine ⟨⟨hn, h.trans hu_le⟩, ?_⟩
          rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
          exact (le_div_iff₀ hu0).mp ((Nat.le_floor_iff (div_nonneg hx hu0.le)).mp h)
      change (∑ n ∈ Icc 1 ⌊x / u⌋₊, (ArithmeticFunction.moebius n : ℝ)) =
        ∑ n ∈ S, layer n u
      rw [← hf, Finset.sum_filter]
      simp only [layer, Set.indicator_apply]
    _ = ∑ n ∈ S, ∫ u in Set.Ioc y x, layer n u :=
      integral_finsetSum S (fun n _ => integrable_layer n)
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      have hn₁ := (mem_Icc.mp hn).1
      have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₁
      have hsub : Set.Ioc y (x / (n : ℝ)) ⊆ Set.Ioc y x :=
        Set.Ioc_subset_Ioc_right (div_le_self hx (by exact_mod_cast hn₁))
      have hlen : y ≤ x / (n : ℝ) := by
        rw [le_div_iff₀ hnpos, mul_comm, ← le_div_iff₀ hy]
        exact (Nat.le_floor_iff (div_nonneg hx hy.le)).mp (mem_Icc.mp hn).2
      dsimp only [layer]
      rw [integral_indicator_const (ArithmeticFunction.moebius n : ℝ) measurableSet_Ioc,
        measureReal_restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        Real.volume_real_Ioc_of_le hlen, smul_eq_mul, mul_comm]

end Zeta23.Step4Compression.Native.DirectSampling
