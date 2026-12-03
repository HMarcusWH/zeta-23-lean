import Zeta23.Step4Compression.Native.S5.QuotientL1
import Zeta23.Step4Compression.Native.S5Prefix.GreenPowers

noncomputable section
open Real MeasureTheory Set Finset
open scoped BigOperators
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

theorem green_zero_of_neg (j : ℕ) (s : ℝ) (hs : s<0) :
    green j s=0 := by
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => simp [green,causalGreenOne,not_le_of_gt hs]
    | succ j => simp [green,not_le_of_gt hs]

/-- The moving inclusive cutoff can be replaced by one fixed finite
cutoff on every left-bounded observation window. -/
theorem local_ramp_fixed_history (j : ℕ) (X t : ℝ)
    (hX : 0<X) (ht : t≤log X) :
    localRamp j X t =
      ∑ n ∈ Icc 1 (Nat.floor X),
        if firstScale X < (n:ℝ) then
          ArithmeticFunction.vonMangoldt n / sqrt (n:ℝ)*green j (t-log (n:ℝ))
        else 0 := by
  unfold localRamp
  have he : exp t≤X := by
    simpa [Real.exp_log hX] using Real.exp_le_exp.mpr ht
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn1,hn2.trans (Nat.floor_mono he)⟩
  · intro n hn hn'
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hnf : ¬n≤Nat.floor (exp t) := by
      intro hh
      exact hn' (Finset.mem_Icc.mpr ⟨hn1,hh⟩)
    have hnexp : exp t<(n:ℝ) := by
      by_contra! h
      exact hnf ((Nat.le_floor_iff' (by omega : n≠0)).mpr h)
    have hh := Real.log_lt_log (exp_pos _) hnexp
    rw [Real.log_exp] at hh
    simp [green_zero_of_neg j _ (sub_neg.mpr hh)]

theorem local_ramp_continuous_on (j : ℕ) (X : ℝ) (hj : 1≤j) (hX : 0<X) :
    ContinuousOn (localRamp j X) (Iic (log X)) := by
  classical
  let f (n : ℕ) (t : ℝ) :=
    if firstScale X < (n:ℝ) then
      ArithmeticFunction.vonMangoldt n / sqrt (n:ℝ)*green j (t-log (n:ℝ))
    else 0
  have hf (n : ℕ) : Continuous (f n) := by
    unfold f
    split_ifs
    · exact continuous_const.mul
        ((causal_green_nonneg_monotone j hj).1.comp (continuous_id.sub continuous_const))
    · exact continuous_const
  have hc : Continuous (fun t=>∑ n ∈ Icc 1 (Nat.floor X),f n t) :=
    continuous_finset_sum _ (fun n _=>hf n)
  exact hc.continuousOn.congr (fun t ht=>local_ramp_fixed_history j X t hX ht)

theorem local_quotient_cost_finite (j : ℕ) (X : ℝ) (hj : 1≤j) (hX : 0<X) :
    (∀ B : ℝ→ℝ, background j B →
      IntegrableOn (fun t=>|localRamp j X t-B t|)
        (Icc (log (firstScale X)) (log X))) ∧
    0≤localQuotient j X ∧
    (∀ B : ℝ→ℝ, background j B →
      localQuotient j X≤∫ t in Icc (log (firstScale X)) (log X), |localRamp j X t-B t|) ∧
    ∀ ε>0, ∃ B : ℝ→ℝ, background j B ∧
      (∫ t in Icc (log (firstScale X)) (log X), |localRamp j X t-B t|) <
        localQuotient j X+ε := by
  refine ⟨?_,quotient_l1_nonneg_and_approx j X (localRamp j X)⟩
  intro B hB
  have hc := (local_ramp_continuous_on j X hj hX).mono
    (show Icc (log (firstScale X)) (log X) ⊆ Iic (log X) from fun _ h=>h.2)
  exact (hc.sub (background_continuous hB).continuousOn).abs.integrableOn_compact
    isCompact_Icc

end Zeta23.Step4Compression.Native.S5
