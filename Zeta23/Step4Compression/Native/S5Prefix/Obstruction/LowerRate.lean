import Zeta23.Step4Compression.Native.S5Prefix.Obstruction.Finite

/-!
Additive S5.P11 negation. The analytic estimates are explicit arguments.
The parameter a stays arbitrary throughout this module.
-/
open Zeta23.Step4Compression.Native.S5
noncomputable section
namespace Zeta23.Step4Compression.Native.S5Prefix.Obstruction

def rate (j : ℕ) (X : ℝ) : ℝ :=
  Real.log (1 + prefixQuad (standardAlpha j) X) / (2 * Real.log X)

def lowerExponent (j : ℕ) (a : ℝ) : ℝ :=
  standardAlpha j / 2 + (1 - standardAlpha j) * a

/-- An eventual lower estimate, with no matching upper estimate. -/
def EventualLower (j : ℕ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, ∀ X : ℝ, H ≤ X → admissibleX X →
    lowerExponent j a - ε ≤ rate j X

/-- The pinned cofinal predicate with a as an explicit parameter. -/
def CofinalAt (j : ℕ) (θ a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ X : ℝ, B ≤ X ∧ admissibleX X ∧
    rate j X ≤ θ * a + ε

theorem alpha_range (j : ℕ) (hj : 1 ≤ j) :
    0 < standardAlpha j ∧ standardAlpha j < 1 := by
  have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold standardAlpha
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 4 * (j : ℝ))).mpr
    linarith

/-- The gap is strictly positive also at a=0 and a=1/2. -/
theorem strict_gap (j : ℕ) (θ a : ℝ) (hj : 1 ≤ j) (hθ : θ < 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) : 0 < lowerExponent j a - θ * a := by
  have hα := (alpha_range j hj).1
  have hid : lowerExponent j a - θ * a =
      standardAlpha j * (1 / 2 - a) + (1 - θ) * a := by
    unfold lowerExponent
    ring
  rw [hid]
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    nlinarith only [hα]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hα.le (sub_nonneg.mpr ha'))
      (mul_pos (sub_pos.mpr hθ) h)

/-- The cofinal quantifiers fail for ε = Δ / 3. -/
theorem not_cofinal (j : ℕ) (θ a : ℝ) (hj : 1 ≤ j) (hθ : θ < 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hl : EventualLower j a) : ¬ CofinalAt j θ a := by
  let ε := (lowerExponent j a - θ * a) / 3
  have he : 0 < ε := div_pos (strict_gap j θ a hj hθ ha ha') (by norm_num)
  obtain ⟨H, hH⟩ := hl ε he
  intro hc
  obtain ⟨X, hX, hadm, hu⟩ := hc ε he H
  have hb := hH X hX hadm
  dsimp [ε] at he hb hu
  linarith only [he, hb, hu]

/-- Analytic input on a single anchored increment, with both integer endpoints fixed. -/
def SignedWitness (j : ℕ) (a : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ H : ℝ, ∀ X : ℝ, H ≤ X → admissibleX X →
    ∃ n : ℕ, cutoff (standardAlpha j) X < n ∧ (n : ℝ) ≤ X / 2 ∧
      X ^ ((1 - standardAlpha j) * (a - 1 / 2) - η) ≤
        |mertensSum n - mertensSum (cutoff (standardAlpha j) X)| / (n : ℝ)

/-- A single eligible signed excursion pays the quadratic cost, including the factor 64. -/
theorem rate_of_excursion (j : ℕ) (a X η : ℝ) (hj : 1 ≤ j) (hX : admissibleX X)
    (h : X ^ ((1 - standardAlpha j) * (a - 1 / 2) - η) ≤ mobiusE (standardAlpha j) X) :
    lowerExponent j a - η - Real.log 64 / (2 * Real.log X) ≤ rate j X := by
  let w := (1 - standardAlpha j) * (a - 1 / 2) - η
  have hx : 0 < X := (Real.exp_pos 4).trans_le hX.1
  have ht : 4 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (4 : ℝ)) hX.1
  have ht' : 0 < 2 * Real.log X := by linarith
  have hw : 0 < X ^ w := Real.rpow_pos_of_pos hx w
  have he : 0 ≤ mobiusE (standardAlpha j) X := hw.le.trans h
  have hq : X * (X ^ w) ^ 2 / 64 ≤ 1 + prefixQuad (standardAlpha j) X := by
    refine le_trans ?_ ((prefixQuad_lower (standardAlpha j) X (alpha_range j hj).2 hX).trans
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hw.le he).mpr h) hx.le) (by norm_num)
  have hlog := Real.log_le_log (by positivity : 0 < X * (X ^ w) ^ 2 / 64) hq
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hx.ne' (by positivity),
    Real.log_pow, Real.log_rpow hx] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  unfold rate
  apply (le_div_iff₀ ht').mpr
  rw [sub_mul, div_mul_cancel₀ _ ht'.ne']
  unfold lowerExponent
  dsimp [w] at hlog
  linarith only [hlog]

theorem lower_of_signedWitness (j : ℕ) (a : ℝ) (hj : 1 ≤ j)
    (hw : SignedWitness j a) : EventualLower j a := by
  intro ε hε
  obtain ⟨H, h⟩ := hw (ε / 2) (half_pos hε)
  refine ⟨max H (Real.exp (Real.log 64 / ε)), ?_⟩
  intro X hx hadm
  obtain ⟨n, hn, hnX, he⟩ := h X ((le_max_left _ _).trans hx) hadm
  have hl := rate_of_excursion j a X (ε / 2) hj hadm
    (he.trans (mobiusE_at _ _ n hn hnX))
  have hT : 4 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (4 : ℝ)) hadm.1
  have hb := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  rw [Real.log_exp] at hb
  have hcost : Real.log 64 / (2 * Real.log X) ≤ ε / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * Real.log X)).mpr
    linarith only [(div_le_iff₀ hε).mp hb]
  linarith only [hl, hcost]

end Zeta23.Step4Compression.Native.S5Prefix.Obstruction
end
