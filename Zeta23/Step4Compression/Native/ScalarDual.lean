module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar upper certificates and block counting

The Hilbert space, operators and observables are inputs. The analytic origin
of the block witnesses and the existence of cofinal certificates are hypotheses.
-/

@[expose] public section

noncomputable section

namespace ScalarDual

/-- Causal product rule before compression. In the intended specialization
A = 1 - K₋, D = K₊ - K₋ and U = A S. The commutator inputs are assumptions. -/
theorem commutator_product {R : Type*} [Ring R] (X A S P D : R)
    (hS : X * S - S * X = P * S) (hA : X * A - A * X = -(D * A))
    (hAP : A * P = P * A) :
    X * (A * S) - (A * S) * X = (P - D) * (A * S) := by
  calc
    _ = (X * A - A * X) * S + A * (X * S - S * X) := by
      simp only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]
    _ = (P - D) * (A * S) := by
      rw [hS, hA, ← mul_assoc A P S, hAP, neg_mul, add_comm, ← sub_eq_add_neg,
        ← sub_mul, ← sub_mul, mul_assoc]

/-- Difference between compressing the product and multiplying compressions. -/
theorem compression_error {R : Type*} [Ring R] (A C π : R) (hid : π * π = π) :
    π * (A * C) * π - (π * A * π) * (π * C * π) = π * A * (1 - π) * C * π := by
  rw [← mul_assoc (π * A * π) (π * C) π, ← mul_assoc (π * A * π) π C,
    mul_assoc (π * A) π π, hid, mul_sub, mul_one, sub_mul, sub_mul, mul_assoc π A C]

open scoped InnerProduct

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def residual (U B : E →L[ℂ] E) (f y : E) : E := (B†) f - (U†) y

/-- This is an identity in the full Hilbert space. -/
theorem split_pairing (U B : E →L[ℂ] E) (f h y : E) (hU : U h = f) :
    (inner ℂ f (B h)).re =
      (inner ℂ y f).re + (inner ℂ (residual U B f y) h).re := by
  rw [residual, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, hU, Complex.sub_re]
  ring

theorem dual_upper (U B : E →L[ℂ] E) (f h y : E) (hU : U h = f) :
    2 * (inner ℂ f (B h)).re ≤
      2 * (inner ℂ y f).re + 2 * ‖residual U B f y‖ * ‖h‖ := by
  have hc := (Complex.re_le_norm (inner ℂ (residual U B f y) h)).trans
    (norm_inner_le_norm (residual U B f y) h)
  rw [split_pairing U B f h y hU]
  linarith

/-- The measured residual r₀ needs a separate bound η for the entire discrepancy. -/
theorem full_residual {r r₀ : E} {ρ η : ℝ} (h₀ : ‖r₀‖ ≤ ρ) (herr : ‖r - r₀‖ ≤ η) :
    ‖r‖ ≤ ρ + η := by
  calc
    ‖r‖ = ‖r₀ + (r - r₀)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖r₀‖ + ‖r - r₀‖ := norm_add_le _ _
    _ ≤ ρ + η := add_le_add h₀ herr

/-- Scalar a includes the non-dual part of the observable u. -/
def Certified (U B : E →L[ℂ] E) (f h : E) (a u A : ℝ) : Prop :=
  U h = f ∧ u = a - 2 * (inner ℂ f (B h)).re ∧
  ∃ (y r₀ : E) (Y ρ η H a₀ : ℝ),
    a₀ ≤ a ∧ (inner ℂ y f).re ≤ Y ∧ ‖r₀‖ ≤ ρ ∧ ‖residual U B f y - r₀‖ ≤ η ∧
    ‖h‖ ≤ H ∧ 2 * Y + 2 * (ρ + η) * H ≤ a₀ + A

theorem certified_lower {U B : E →L[ℂ] E} {f h : E} {a u A : ℝ}
    (hc : Certified U B f h a u A) : -A ≤ u := by
  obtain ⟨hU, hu, y, r₀, Y, ρ, η, H, a₀, ha, hY, h₀, herr, hH, hcost⟩ := hc
  have hr := full_residual h₀ herr
  have hp := mul_le_mul hr hH (norm_nonneg h) ((norm_nonneg _).trans hr)
  have hd := dual_upper U B f h y hU
  linarith

end Hilbert

/-- Two real inequalities for the angular sector used by the three-term factor. -/
theorem sector_bounds (a b c d : ℝ)
    (ha : 1 / 4 ≤ a) (hb : 1 / 2 ≤ b) (hc : 1 / 4 ≤ c) (hd : 1 / 2 ≤ d) :
    1 / 4 ≤ a * d + b * c ∧ b + d ≤ 4 * (a * d + b * c) := by
  have had := mul_le_mul_of_nonneg_right ha (show 0 ≤ d by linarith)
  have hbc := mul_le_mul_of_nonneg_left hc (show 0 ≤ b by linarith)
  constructor <;> linarith

/-- Given the two normalized powers, a nonnegative factor of mass at most
five annihilates the complex site. M and N stand for R^m and R^n. -/
theorem three_term_factor (z : ℂ) (m n : ℕ) (M N a b c d : ℝ)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (ha : 1 / 4 ≤ a) (hb : 1 / 2 ≤ b) (hc : 1 / 4 ≤ c) (hd : 1 / 2 ≤ d)
    (hrm : (z ^ m).re = -a * M) (him : (z ^ m).im = b * M)
    (hrn : (z ^ n).re = -c * N) (hin : (z ^ n).im = -d * N) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 1 + x + y ≤ 5 ∧
      1 + (x : ℂ) * z ^ m + (y : ℂ) * z ^ n = 0 := by
  let D := a * d + b * c
  obtain ⟨hl, hm⟩ := sector_bounds a b c d ha hb hc hd
  have hD : 0 < D := by unfold D; linarith
  have hMp : 0 < M := by linarith
  have hNp : 0 < N := by linarith
  let x := d / (D * M)
  let y := b / (D * N)
  have hx : 0 ≤ x := div_nonneg (by linarith) (mul_nonneg hD.le hMp.le)
  have hy : 0 ≤ y := div_nonneg (by linarith) (mul_nonneg hD.le hNp.le)
  have hxd : x * (D * M) = d := div_mul_cancel₀ _ (mul_pos hD hMp).ne'
  have hyb : y * (D * N) = b := div_mul_cancel₀ _ (mul_pos hD hNp).ne'
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hM (mul_nonneg hx hD.le)
    have h2 := mul_le_mul_of_nonneg_left hN (mul_nonneg hy hD.le)
    refine le_of_mul_le_mul_right ?_ hD
    change b + d ≤ 4 * D at hm
    linarith only [h1, h2, hm, hxd, hyb]
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hrm, hrn, Complex.zero_re]
      apply mul_right_cancel₀ hD.ne'
      have hdef : D = a * d + b * c := rfl
      linarith only [hdef, congrArg (fun t => a * t) hxd, congrArg (fun t => c * t) hyb]
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add, him, hin, Complex.zero_im]
      apply mul_right_cancel₀ hD.ne'
      linarith only [congrArg (fun t => b * t) hxd, congrArg (fun t => d * t) hyb]


/-- The factor 2 and any multiplicities can be absorbed into c. -/
def mainTerm {ι : Type*} (T : Finset ι) (c z : ι → ℂ) (j : ℕ) : ℝ :=
  ∑ p ∈ T, (c p * z p ^ j).re

/-- A common root condition on the translated weights removes each site exactly. -/
theorem cancel_main {ι : Type*} (T : Finset ι) (c z : ι → ℂ)
    (s : Finset ℕ) (q : ℕ → ℝ) (j : ℕ)
    (hroot : ∀ p ∈ T, ∑ i ∈ s, (q i : ℂ) * z p ^ i = 0) :
    ∑ i ∈ s, q i * mainTerm T c z (j + i) = 0 := by
  simp only [mainTerm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  have hc : ∑ i ∈ s, (q i : ℂ) * (c p * z p ^ (j + i)) = 0 := by
    calc
      _ = c p * z p ^ j * ∑ i ∈ s, (q i : ℂ) * z p ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      _ = 0 := by rw [hroot p hp, mul_zero]
  have hr := congrArg Complex.re hc
  rw [Complex.re_sum, Complex.zero_re] at hr
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using hr

/-- The true sum inherits a uniform tail error times the total coefficient mass. -/
theorem tail_cost (u v : ℕ → ℝ) (j : ℕ) (s : Finset ℕ) (q : ℕ → ℝ)
    (Q ε : ℝ) (he : 0 ≤ ε) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hmass : ∑ i ∈ s, q i ≤ Q) (hzero : ∑ i ∈ s, q i * v (j + i) = 0)
    (herr : ∀ i ∈ s, |u (j + i) - v (j + i)| ≤ ε) :
    |∑ i ∈ s, q i * u (j + i)| ≤ Q * ε := by
  calc
    _ = |∑ i ∈ s, q i * (u (j + i) - v (j + i))| := by
      simp only [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
    _ ≤ ∑ i ∈ s, |q i * (u (j + i) - v (j + i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, q i * ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hq i hi)]
      exact mul_le_mul_of_nonneg_left (herr i hi) (hq i hi)
    _ ≤ Q * ε := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hmass he

/-- Nonnegative shifts with coefficient 1 at the origin convert a large
positive sample into a negative one, provided the translated sum is small. -/
theorem force_negative (u : ℕ → ℝ) (j : ℕ) (s : Finset ℕ) (q : ℕ → ℝ)
    (A Q : ℝ) (hA : 0 ≤ A) (hz : 0 ∈ s) (hunit : q 0 = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hmass : ∑ i ∈ s, q i ≤ Q)
    (hbig : 2 * Q * A < u j)
    (hcancel : ∑ i ∈ s, q i * u (j + i) ≤ u j / 2) :
    ∃ i ∈ s, u (j + i) < -A := by
  by_contra hno
  have hnonneg : ∀ i ∈ s, 0 ≤ q i * (u (j + i) + A) := by
    intro i hi
    have hu : -A ≤ u (j + i) := le_of_not_gt (fun h => hno ⟨i, hi, h⟩)
    exact mul_nonneg (hq i hi) (by linarith)
  have hs := Finset.single_le_sum hnonneg hz
  simp only [hunit, Nat.add_zero, one_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hs
  have hbound := mul_le_mul_of_nonneg_right hmass hA
  linarith

/-- There are m disjoint half-open blocks of length b in [0,n). -/
theorem packed_witnesses {n b m : ℕ} (S : Finset ℕ) (hfit : m * b ≤ n)
    (blocks : ∀ k : ℕ, k + b ≤ n → ∃ j ∈ S, k ≤ j ∧ j < k + b) :
    m ≤ S.card := by
  have hw (i : Fin m) : ∃ j ∈ S, i.val * b ≤ j ∧ j < (i.val + 1) * b := by
    have hi : (i.val + 1) * b ≤ n :=
      (Nat.mul_le_mul_right b (show i.val + 1 ≤ m from i.isLt)).trans hfit
    rw [Nat.add_mul, Nat.one_mul] at hi ⊢
    exact blocks _ hi
  let f (i : Fin m) := (hw i).choose
  have hf (i : Fin m) : f i ∈ S ∧ i.val * b ≤ f i ∧ f i < (i.val + 1) * b :=
    (hw i).choose_spec
  have hstrict : StrictMono f := by
    intro i j hij
    exact (hf i).2.2.trans_le
      ((Nat.mul_le_mul_right b (show i.val + 1 ≤ j.val from hij)).trans (hf j).2.1)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) f
    (fun i _ => (hf i).1) hstrict.injective.injOn
  simpa using hcard

/-- A concrete eventual size condition, implied by subpower block lengths at L = n². -/
theorem blocks_fit {n b : ℕ} (hn : 0 < n) (hb : (2 * b) ^ 2 ≤ n) :
    (Nat.sqrt n + 1) * b ≤ n := by
  have hs : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  calc
    (Nat.sqrt n + 1) * b ≤ (Nat.sqrt n + Nat.sqrt n) * b :=
      Nat.mul_le_mul_right b (Nat.add_le_add_left hs _)
    _ = Nat.sqrt n * (2 * b) := by ring
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_left _ (Nat.le_sqrt'.mpr hb)
    _ ≤ n := Nat.sqrt_le n

/-- An abstract block condition for a single n, with u indexed from 0. -/
def NegativeBlocks (n : ℕ) (u : ℕ → ℝ) (A : ℝ) : Prop :=
  ∃ b : ℕ, (2 * b) ^ 2 ≤ n ∧
    ∀ k : ℕ, k + b ≤ n → ∃ j : ℕ, k ≤ j ∧ j < k + b ∧ u j < -A

theorem too_many_exceptions {n : ℕ} {u : ℕ → ℝ} {A : ℝ}
    (hn : 0 < n) (hblocks : NegativeBlocks n u A) (S : Finset ℕ)
    (hgood : ∀ j < n, j ∉ S → -A ≤ u j) : Nat.sqrt n < S.card := by
  obtain ⟨b, hb, hw⟩ := hblocks
  apply packed_witnesses S (blocks_fit hn hb)
  intro k hk
  obtain ⟨j, hlow, hhigh, hneg⟩ := hw k hk
  exact ⟨j, Classical.byContradiction fun hj => hneg.not_ge (hgood j (hhigh.trans_le hk) hj), hlow, hhigh⟩

/-- A conditional implication. P and the array u are fixed before the certificates. -/
theorem cofinal_transfer (P : Prop) (u : ℕ → ℕ → ℝ) (A : ℕ → ℝ)
    (hfailure : ¬P → ∃ N : ℕ, ∀ n ≥ N, NegativeBlocks n (u n) (A n))
    (hpass : ∀ M : ℕ, ∃ n ≥ M, ∃ S : Finset ℕ, S.card ≤ Nat.sqrt n ∧
      ∀ j < n, j ∉ S → -A n ≤ u n j) : P := by
  by_contra h
  obtain ⟨N, hN⟩ := hfailure h
  obtain ⟨n, hn, S, hcard, hgood⟩ := hpass (N + 1)
  have hblocks := hN n (Nat.le_trans (Nat.le_succ N) hn)
  exact (too_many_exceptions ((Nat.zero_lt_succ N).trans_le hn) hblocks S hgood).not_ge hcard

/-- A translated sum certifies a negative member of each block even when the
large member supplied by the analytic argument has unknown sign. -/
theorem negative_blocks_of_samples {n b : ℕ} (u : ℕ → ℝ) (A Q : ℝ)
    (s : Finset ℕ) (q : ℕ → ℝ) (hA : 0 ≤ A) (hQ : 1 ≤ Q)
    (hz : 0 ∈ s) (hunit : q 0 = 1) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hmass : ∑ i ∈ s, q i ≤ Q) (hb : (2 * b) ^ 2 ≤ n)
    (hsamples : ∀ k : ℕ, k + b ≤ n → ∃ j : ℕ,
      k ≤ j ∧ (∀ i ∈ s, j + i < k + b) ∧ 2 * Q * A < |u j| ∧
        |∑ i ∈ s, q i * u (j + i)| ≤ |u j| / 2) :
    NegativeBlocks n u A := by
  refine ⟨b, hb, ?_⟩
  intro k hk
  obtain ⟨j, hj, hinside, hbig, hcancel⟩ := hsamples k hk
  rcases le_or_gt 0 (u j) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hbig hcancel
    obtain ⟨i, hi, hneg⟩ := force_negative u j s q A Q hA hz hunit hq hmass hbig
      ((le_abs_self _).trans hcancel)
    exact ⟨j + i, hj.trans (Nat.le_add_right j i), hinside i hi, hneg⟩
  · rw [abs_of_neg hneg] at hbig
    have hQA := mul_le_mul_of_nonneg_right hQ hA
    have hj' : j < k + b := by simpa using hinside 0 hz
    exact ⟨j, hj, hj', by linarith⟩

/-- All data for the physical observable are fixed as functions of n,j.
Only the auxiliary dual witnesses and error budgets can vary in a certificate. -/
theorem cofinal_certificates {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)]
    (P : Prop) (u : ℕ → ℕ → ℝ) (A : ℕ → ℝ)
    (U B : ∀ n, E n →L[ℂ] E n) (f h : ∀ n, ℕ → E n) (a : ℕ → ℕ → ℝ)
    (hfailure : ¬P → ∃ N : ℕ, ∀ n ≥ N, NegativeBlocks n (u n) (A n))
    (hpass : ∀ M : ℕ, ∃ n ≥ M, ∃ S : Finset ℕ, S.card ≤ Nat.sqrt n ∧
      ∀ j < n, j ∉ S → Certified (U n) (B n) (f n j) (h n j) (a n j) (u n j) (A n)) :
    P := by
  apply cofinal_transfer P u A hfailure
  intro M
  obtain ⟨n, hn, S, hcard, hcert⟩ := hpass M
  exact ⟨n, hn, S, hcard, fun j hj hjS => certified_lower (hcert j hj hjS)⟩

end ScalarDual
