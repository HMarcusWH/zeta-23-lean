module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# A cofinal scale test for two modulated vectors

This file formalizes the removable multiplier, its large-scale limit, the
two-by-two determinant inference, and the order of the two limits in
research/step4-local-20261212/local/proofs/Scale.md. The signal estimates
that connect the physical Weil pairing to the score remain paper inputs.
The cofinal determinant upper on the mixed entry is an open supplier.
-/

@[expose] public section

open Filter
open scoped Topology
noncomputable section

namespace Zeta23.Step4Compression.Native.LocalScale

/-- The factor sinh(z)/z with the derivative value at the removable point. -/
def factor (z : ℂ) : ℂ := dslope Complex.sinh 0 z

theorem factor_zero : factor 0 = 1 := by
  rw [factor, dslope_same, (Complex.hasDerivAt_sinh 0).deriv, Complex.cosh_zero]

theorem factor_of_ne {z : ℂ} (hz : z ≠ 0) : factor z = Complex.sinh z / z := by
  simp [factor, dslope_of_ne _ hz, slope_def_field]

def multiplier (c : ℝ) (w : ℂ) (q : ℕ) : ℂ :=
  factor ((w - Complex.I * c) / (q : ℂ))

theorem multiplier_tendsto (c : ℝ) (w : ℂ) :
    Tendsto (multiplier c w) atTop (𝓝 1) := by
  have hc : ContinuousAt factor 0 :=
    continuousAt_dslope_same.mpr (Complex.hasDerivAt_sinh 0).differentiableAt
  have h := hc.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat (w - Complex.I * c))
  rw [factor_zero] at h
  exact h

/-- Exponentiated score. This remains meaningful at a zero of a multiplier. -/
def gain (a b : ℝ) (w : ℂ) (q : ℕ) : ℝ :=
  Real.exp w.re * ‖multiplier a w q * multiplier b w q‖

theorem gain_tendsto (a b : ℝ) (w : ℂ) :
    Tendsto (gain a b w) atTop (𝓝 (Real.exp w.re)) := by
  unfold gain
  simpa only [one_mul, norm_one, mul_one] using
    (((multiplier_tendsto a w).mul (multiplier_tendsto b w)).norm.const_mul (Real.exp w.re))

theorem right_site_eventually_visible (a b : ℝ) {w : ℂ} (hw : 0 < w.re) :
    ∀ᶠ q in atTop, 1 < gain a b w q :=
  (gain_tendsto a b w).eventually (lt_mem_nhds (Real.one_lt_exp_iff.mpr hw))

/-- The extra square-root number of factors used for tie breaking cannot
suppress a strictly growing site. No quantitative separation from one is needed. -/
theorem gain_beats_tie_break {g m : ℝ} (hg : 1 < g) (hm : 0 < m) :
    Tendsto (fun n : ℕ => g ^ n * m ^ n.sqrt) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ => g ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hg
  obtain ⟨k, hk⟩ := (hpow.eventually (eventually_ge_atTop (1 / m))).exists
  have hkm : 1 ≤ g ^ k * m := (div_le_iff₀ hm).mp hk
  apply tendsto_atTop.2
  intro B
  obtain ⟨K, hK⟩ := (hpow.eventually (eventually_ge_atTop B)).exists
  filter_upwards [eventually_ge_atTop ((K + k + 1) * (K + k + 1))] with n hn
  have hs : K + k + 1 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hs1 : 1 ≤ n.sqrt := by omega
  have room : K + k * n.sqrt ≤ n := by
    calc
      _ ≤ K * n.sqrt + k * n.sqrt :=
        Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left K hs1) _
      _ = (K + k) * n.sqrt := (Nat.add_mul _ _ _).symm
      _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := Nat.sqrt_le n
  have hgp : 0 < g := lt_trans zero_lt_one hg
  calc
    B ≤ g ^ K := hK
    _ ≤ g ^ K * (g ^ k * m) ^ n.sqrt :=
      le_mul_of_one_le_right (pow_nonneg hgp.le _) (one_le_pow₀ hkm)
    _ = g ^ (K + k * n.sqrt) * m ^ n.sqrt := by
      rw [mul_pow, pow_add, pow_mul, mul_assoc]
    _ ≤ g ^ n * m ^ n.sqrt :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg.le room) (pow_nonneg hm.le _)

/-- It is enough to lower bound the mixed energy by a positive constant
times an exponential with the actual square-root tie-breaking loss. -/
theorem mixed_escape_of_envelope {energy : ℕ → ℝ} {C g m : ℝ}
    (hc : 0 < C) (hg : 1 < g) (hm : 0 < m)
    (bound : ∀ᶠ n in atTop, C * (g ^ n * m ^ n.sqrt) ≤ energy n) :
    Tendsto energy atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [bound, (gain_beats_tie_break hg hm).eventually
    (eventually_ge_atTop (B / C))] with n hn h
  exact le_trans ((div_le_iff₀' hc).mp h) hn


/-- The diagonals and the modulus of the mixed entry at one displacement. -/
structure Entries where
  left : ℝ
  right : ℝ
  mixedNorm : ℝ

def Entries.det (x : Entries) : ℝ := x.left * x.right - x.mixedNorm ^ 2

theorem det_lt_of_large_mixed {x : Entries} {C : ℝ}
    (hd : x.left * x.right ≤ C) (hm : C + 1 < x.mixedNorm ^ 2) :
    x.det < -1 := by
  unfold Entries.det
  linarith

/-- A fixed scale passes cofinally when the mixed energy stays within one
unit of the product of the two diagonals at arbitrarily late indices. -/
def Passes (A : ℕ → ℕ → Entries) (q : ℕ) : Prop :=
  ∃ᶠ n in atTop, -1 ≤ (A q n).det

theorem fails_of_escape {A : ℕ → ℕ → Entries} {q : ℕ}
    (diag : ∃ C : ℝ, ∀ᶠ n in atTop, (A q n).left * (A q n).right ≤ C)
    (mixed : Tendsto (fun n => (A q n).mixedNorm ^ 2) atTop atTop) :
    ¬ Passes A q := by
  obtain ⟨C, hC⟩ := diag
  intro hp
  obtain ⟨n, hn, hd, hm⟩ :=
    ((show ∃ᶠ n in atTop, -1 ≤ (A q n).det from hp).and_eventually (hC.and (mixed.eventually (eventually_gt_atTop (C + 1))))).exists
  exact (not_lt_of_ge hn) (det_lt_of_large_mixed hd hm)

theorem passes_of_decay {A : ℕ → ℕ → Entries} {q : ℕ}
    (diag : ∀ᶠ n in atTop, 0 ≤ (A q n).left * (A q n).right)
    (mixed : Tendsto (fun n => (A q n).mixedNorm ^ 2) atTop (𝓝 0)) :
    Passes A q := by
  apply Eventually.frequently
  filter_upwards [diag, mixed.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by exact zero_lt_one))]
    with n hd hm
  change (A q n).mixedNorm ^ 2 < 1 at hm
  unfold Entries.det
  linarith

/-- Use a fixed site before choosing q. The witness n can depend on q.
No assumption is made that the displacement supremum is attained. -/
theorem exclude_right_sites (a b : ℝ) (S : Set ℂ) (A : ℕ → ℕ → Entries)
    (diag : ∀ᶠ q in atTop, ∃ C : ℝ, ∀ᶠ n in atTop, (A q n).left * (A q n).right ≤ C)
    (escape : ∀ᶠ q in atTop, (∃ w ∈ S, 1 < gain a b w q) →
      Tendsto (fun n => (A q n).mixedNorm ^ 2) atTop atTop)
    (upper : ∃ᶠ q in atTop, Passes A q) :
    ∀ w ∈ S, w.re ≤ 0 := by
  intro w hw
  by_contra! h
  obtain ⟨q, hq, hd, he, hv⟩ :=
    (upper.and_eventually (diag.and (escape.and (right_site_eventually_visible a b h)))).exists
  exact fails_of_escape hd (he ⟨w, hw, hv⟩) hq

/-- If the sites are closed under reflection w ↦ -w, the same hypotheses
confine every site to the imaginary axis. -/
theorem centered_sites (a b : ℝ) (S : Set ℂ) (A : ℕ → ℕ → Entries)
    (reflection : ∀ w ∈ S, -w ∈ S)
    (diag : ∀ᶠ q in atTop, ∃ C : ℝ, ∀ᶠ n in atTop, (A q n).left * (A q n).right ≤ C)
    (escape : ∀ᶠ q in atTop, (∃ w ∈ S, 1 < gain a b w q) →
      Tendsto (fun n => (A q n).mixedNorm ^ 2) atTop atTop)
    (upper : ∃ᶠ q in atTop, Passes A q) :
    ∀ w ∈ S, w.re = 0 := by
  have hu := exclude_right_sites a b S A diag escape upper
  intro w hw
  apply le_antisymm (hu w hw)
  simpa using hu (-w) (reflection w hw)

/-- A logical counterexample to interchanging the two quantifiers.
This array is only a countermodel for that inference. -/
theorem order_matters :
    (∀ n : ℕ, ∀ᶠ q in atTop, n ≤ q) ∧
    ¬ (∃ᶠ q : ℕ in atTop, ∃ᶠ n in atTop, n ≤ q) := by
  refine ⟨fun n => eventually_ge_atTop n, ?_⟩
  intro h
  obtain ⟨q, hq⟩ := h.exists
  obtain ⟨n, hn, hgt⟩ := (hq.and_eventually (eventually_gt_atTop q)).exists
  exact (not_lt_of_ge hn) hgt

end Zeta23.Step4Compression.Native.LocalScale
