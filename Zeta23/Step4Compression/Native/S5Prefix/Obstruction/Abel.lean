import Zeta23.Step4Compression.Native.S5Prefix.Obstruction.Pinned

/-! A single complex test chosen before the horizon. The finite argument
removes the early terms, including n = M, and extracts an integer witness. -/
noncomputable section
open Zeta23.OPICATerminal Zeta23.Step4Compression.Native.S5
namespace Zeta23.Step4Compression.Native.S5Prefix.Obstruction

def muC (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℝ) : ℂ)

def centered (M n : ℕ) : ℂ := ((mertensSum n - mertensSum M : ℝ) : ℂ)

def pairing (w : ℕ → ℂ) (N : ℕ) : ℂ := ∑ i ∈ Finset.Ioc 0 N, muC i * w i

def variation (w : ℕ → ℂ) (M N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ioc M N, ‖w i - w (i+1)‖

theorem centered_abel (w : ℕ → ℂ) (M N : ℕ) (hm : M ≤ N) :
    pairing w N - pairing w M =
      centered M N * w (N+1) +
        ∑ i ∈ Finset.Ioc M N, centered M i * (w i - w (i+1)) := by
  induction N, hm using Nat.le_induction with
  | base => simp [centered]
  | succ n hn ih =>
    have step : centered M (n+1) = centered M n + muC (n+1) := by
      unfold centered mertensSum muC
      rw [Finset.sum_range_succ, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sub]
      ring
    have add : pairing w (n+1) = pairing w n + muC (n+1) * w (n+1) :=
      Finset.sum_Ioc_succ_top (Nat.zero_le n) _
    rw [add, Finset.sum_Ioc_succ_top hn, step, add_sub_right_comm, ih]
    ring

theorem extract_increment (w : ℕ → ℂ) (M N : ℕ) (L : ℝ) (hm : M ≤ N)
    (hL : 0 < L) (hz : w (N+1) = 0) (hv : variation w M N ≤ 1)
    (hsmall : ‖pairing w M‖ ≤ L) (hbig : 3 * L ≤ ‖pairing w N‖) :
    ∃ i : ℕ, M < i ∧ i ≤ N ∧ L ≤ |mertensSum i - mertensSum M| := by
  by_contra h
  have hb (i : ℕ) (hi : i ∈ Finset.Ioc M N) : ‖centered M i‖ ≤ L := by
    rw [centered, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
    exact le_of_lt (lt_of_not_ge fun H => h ⟨i,h1,h2,H⟩)
  have htail : ‖pairing w N - pairing w M‖ ≤ L := by
    rw [centered_abel w M N hm, hz, mul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.Ioc M N, L * ‖w i - w (i+1)‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb i hi) (norm_nonneg _)
      _ = L * variation w M N := by rw [variation, Finset.mul_sum]
      _ ≤ L := mul_le_of_le_one_right hL.le hv
  have hnorm := norm_sub_norm_le (pairing w N) (pairing w M)
  linarith only [htail, hnorm, hbig, hsmall, hL]

/-- Analytic input. One W and one constant work on every sufficiently late
admissible real horizon at each tolerance. See AnalyticAudit.md, section 1. -/
def FixedTest (j : ℕ) (a : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d < standardAlpha j →
    ∃ (β c H : ℝ) (W : ℝ → ℂ), 1/2 + a - d ≤ β ∧ 0 < c ∧
      ∀ X : ℝ, H ≤ X → admissibleX X →
        let M := cutoff (standardAlpha j) X
        let Y := X ^ (1 - standardAlpha j + d)
        let N := Nat.floor Y
        let w := fun i : ℕ => W ((i : ℝ) / Y)
        M ≤ N ∧ w (N+1) = 0 ∧ variation w M N ≤ 1 ∧
          ‖pairing w M‖ ≤ c * Y ^ β ∧ 3 * (c * Y ^ β) ≤ ‖pairing w N‖

theorem powerArc_of_fixedTest (j : ℕ) (a : ℝ) (h : FixedTest j a) : PowerArc j a := by
  intro d hd hd'
  obtain ⟨β,c,H,W,hβ,hc,hW⟩ := h d hd hd'
  refine ⟨β,c,H,hβ,hc,?_⟩
  intro X hX ha
  have hx : 0 < X := (Real.exp_pos _).trans_le ha.1
  let Y := X ^ (1 - standardAlpha j + d)
  have hy : 0 < Y := Real.rpow_pos_of_pos hx _
  obtain ⟨hm,hz,hv,hs,hb⟩ := hW X hX ha
  obtain ⟨i,hi,hi',hil⟩ := extract_increment _ _ _ _
    hm (mul_pos hc (Real.rpow_pos_of_pos hy β)) hz hv hs hb
  exact ⟨i,hi,(Nat.cast_le.mpr hi').trans (Nat.floor_le hy.le),hil⟩

theorem not_quadContraction_of_fixedTest (j : ℕ) (θ : ℝ) (hj : 1 ≤ j)
    (hθ : θ < 1) (h : FixedTest j displacement) : ¬ quadContraction j θ :=
  not_quadContraction_of_powerArc j θ hj hθ (powerArc_of_fixedTest _ _ h)

end Zeta23.Step4Compression.Native.S5Prefix.Obstruction
end
