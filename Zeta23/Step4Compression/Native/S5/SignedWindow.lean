import Zeta23.Step4Compression.Native.S5Prefix.Obstruction.Excursion
import Zeta23.Step4Compression.Native.S5.SamplingDefinitions
import Zeta23.Step4Compression.Native.S5.QuotientL1

/-! Separate from quad-fixed. The Fourier estimate and the retained estimate are
explicit hypotheses. This module proves transport and the direct receiver. -/
noncomputable section
open MeasureTheory Set
open Zeta23.OPICATerminal
open Zeta23.Step4Compression.Native.S5Prefix.Obstruction
namespace Zeta23.Step4Compression.Native.S5.SignedWindow

def twist (r s : ℕ) (τ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (r+1) s,
    (((ArithmeticFunction.moebius m : ℝ) / Real.sqrt m : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (τ : ℂ) * (Real.log m : ℂ))

def residual (j : ℕ) (B χ : ℝ → ℝ) (X v : ℝ) : ℝ :=
  χ (v + 2 * Real.log (Real.log X)) * (greenSampling j (Real.exp v) - B v)

def transform (f : ℝ → ℝ) (τ : ℝ) : ℂ :=
  ∫ v : ℝ, (f v : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (v : ℂ))

def band (j : ℕ) (B χ : ℝ → ℝ) (X : ℝ) (U : ℕ) (H t : ℝ) : ℝ :=
  (∫ τ in Icc (-H) H, Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) *
    transform (residual j B χ X) τ * twist U (Nat.floor (X/2)) τ).re / (2 * Real.pi)

def retained (B χ : ℝ → ℝ) (X : ℝ) : ℝ → ℝ :=
  band 1 B χ X (Nat.floor (firstScale X * X ^ (-(1:ℝ)/8))) (X ^ ((1:ℝ)/8))

/-- Corollary (16), after absorbing a constant. This is a target, not a proof. -/
def CutoffComparison (j : ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, ∀ X : ℝ, H ≤ X → admissibleX X →
    |localQuotient j X - longQuotient j α X| ≤
      X ^ (displacement - α * (2 * (j : ℝ) - 1/2 + displacement) + ε)

def window (X : ℝ) := Icc (Real.log (firstScale X)) (Real.log X)

/-- Eventual signed error with integrability included to exclude totalized
integrals. The chosen background can depend on the horizon. -/
def FieldError (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, ∀ X : ℝ, H ≤ X → admissibleX X →
    let f := longMobius 1 (standardAlpha 1) X
    IntegrableOn f (window X) ∧ IntegrableOn (P X) (window X) ∧
    ∃ B : ℝ → ℝ, background 1 B ∧
      (∫ t in window X, |f t - (P X t + B t)|) ≤ X ^ (displacement - 3/16 + ε)

def Comparison (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, ∀ X : ℝ, H ≤ X → admissibleX X →
    |longStandard 1 X - quotientL1 1 X (P X)| ≤ X ^ (displacement - 3/16 + ε)

/-- Missing estimate (17) for one fixed theta. -/
def Saving (P : ℝ → ℝ → ℝ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ X : ℝ, L ≤ X ∧ admissibleX X ∧
    quotientL1 1 X (P X) ≤ X ^ (θ * displacement + ε)

theorem comparison_of_fieldError (P : ℝ → ℝ → ℝ) (hf : FieldError P) :
    Comparison P := by
  intro ε hε
  obtain ⟨H,hH⟩ := hf ε hε
  refine ⟨H, ?_⟩
  intro X hx ha
  obtain ⟨h1,h2,B,hB,h3⟩ := hH X hx ha
  have hb : IntegrableOn B (window X) :=
    (background_continuous hB).continuousOn.integrableOn_compact isCompact_Icc
  let f := longMobius 1 (standardAlpha 1) X
  let e := fun t => f t - (P X t + B t)
  have he : IntegrableOn e (window X) := h1.sub (h2.add hb)
  exact (quotient_l1_lipschitz_mod_background 1 X f (P X) B e h1 h2 he hB
    (fun t => by dsimp [e]; ring)).trans h3

theorem contract_of_comparison (P : ℝ → ℝ → ℝ) (θ : ℝ)
    (he : Comparison P) (hs : Saving P θ) : S5Contract 1 (max θ (5/8)) := by
  intro ε hε L
  have hd := half_pos hε
  obtain ⟨H,hH⟩ := he (ε/2) hd
  obtain ⟨X,hX,ha,hq⟩ := hs (ε/2) hd (max L (max H (Real.exp (Real.log 3 / (ε/2)))))
  obtain ⟨hL,hrest⟩ := max_le_iff.mp hX
  obtain ⟨hh,h3⟩ := max_le_iff.mp hrest
  refine ⟨X,hL,ha,?_⟩
  have hx : 1 < X :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 4)).trans_le ha.1
  have hx0 := zero_lt_one.trans hx
  let b := max θ (5/8)
  let r := b * displacement + ε/2
  have hb : 5/8 ≤ b := le_max_right _ _
  have hq' : quotientL1 1 X (P X) ≤ X ^ r :=
    hq.trans (Real.rpow_le_rpow_of_exponent_le hx.le
      (add_le_add_left (mul_le_mul_of_nonneg_right
        (show θ ≤ b from le_max_left _ _) displacement_nonneg) _))
  have ha' : displacement - 3/16 ≤ b * displacement := by
    have ht := mul_le_mul_of_nonneg_right hb displacement_nonneg
    linarith only [ht,displacement_le_half]
  have hl : longStandard 1 X - quotientL1 1 X (P X) ≤ X ^ r :=
    ((le_abs_self _).trans (hH X hh ha)).trans
      (Real.rpow_le_rpow_of_exponent_le hx.le (add_le_add_left ha' _))
  have hr : 0 ≤ r :=
    add_nonneg (mul_nonneg (le_trans (by norm_num) hb) displacement_nonneg) hd.le
  have hbound : 1 + longStandard 1 X ≤ X ^ (b * displacement + ε) := by
    calc
      _ ≤ X ^ r * 3 := by linarith only [hl,hq',Real.one_le_rpow hx.le hr]
      _ ≤ X ^ r * X ^ (ε/2) := mul_le_mul_of_nonneg_left
        (pay_constant 3 (ε/2) X (by norm_num) hd h3) (Real.rpow_pos_of_pos hx0 r).le
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; dsimp [r]; ring
  have hn : 0 ≤ longStandard 1 X :=
    (quotient_l1_nonneg_and_approx 1 X (longMobius 1 (standardAlpha 1) X)).1
  have hlog := Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one hn) hbound
  rw [Real.log_rpow hx0] at hlog
  exact (div_le_iff₀ (Real.log_pos hx)).mpr hlog

theorem supplier_of_retained (B χ : ℝ → ℝ) (θ : ℝ) (hθ : θ < 1)
    (he : FieldError (retained B χ)) (hs : Saving (retained B χ) θ) :
    long_mobius_contraction_supplier_independent_target :=
  ⟨1, le_rfl, max θ (5/8), le_trans (by norm_num) (le_max_right _ _),
    max_lt hθ (by norm_num), contract_of_comparison _ θ (comparison_of_fieldError _ he) hs⟩

end Zeta23.Step4Compression.Native.S5.SignedWindow
end
