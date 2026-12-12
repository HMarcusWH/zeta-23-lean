import Zeta23.CCM.UniversalSincSourceComplexTransform

/- Literal supplemental comparisons for the eleven public Gevrey declarations.
   These targets confer no admission. -/

noncomputable section

open Filter Finset
open scoped Topology
open Zeta23.CCM.UniversalSinc

namespace GevreyExpected

def norm_sin_le_exp_abs_im : Prop :=
  ∀ (z : ℂ), ‖Complex.sin z‖ ≤ Real.exp |z.im|

def norm_cos_le_exp_abs_im : Prop :=
  ∀ (z : ℂ), ‖Complex.cos z‖ ≤ Real.exp |z.im|

def norm_sinc_le_exp_abs_im : Prop :=
  ∀ (z : ℂ), ‖sinc z‖ ≤ Real.exp |z.im|

def norm_sinc_le_strip_min : Prop :=
  ∀ (z : ℂ) (hr : z.re ≠ 0), ‖sinc z‖ ≤ Real.exp |z.im| * min 1 (1 / |z.re|)

def norm_scaled_sinc_le : Prop :=
  ∀ (z : ℂ) {w : ℝ} (hw : 0 ≤ w), ‖sinc ((w : ℂ) * z)‖ ≤ Real.exp (w * |z.im|)

def norm_scaled_sinc_le_strip_min : Prop :=
  ∀ (z : ℂ) {w : ℝ} (hw : 0 < w) (hr : z.re ≠ 0),
    ‖sinc ((w : ℂ) * z)‖ ≤ Real.exp (w * |z.im|) * min 1 (1 / (w * |z.re|))

def norm_prefix_le : Prop :=
  ∀ (z : ℂ) {s : ℝ} (hs : 0 < s) (N M : ℕ)
    (hbudget : 2 * (N : ℝ) * ((N : ℝ) + 1) ≤ s * |z.re|),
    ‖∏ n ∈ range M, sinc ((width s n : ℂ) * z)‖ ≤
      Real.exp ((∑ n ∈ range M, width s n) * |z.im|) * (1 / 2 : ℝ) ^ min M N

def norm_product_le_strip_half_pow : Prop :=
  ∀ (z : ℂ) {s : ℝ} (hs : 0 < s) (N : ℕ)
    (hbudget : 2 * (N : ℝ) * ((N : ℝ) + 1) ≤ s * |z.re|),
    ‖product s z‖ ≤ Real.exp (s * |z.im|) * (1 / 2 : ℝ) ^ N

def norm_product_le_gevrey : Prop :=
  ∀ (z : ℂ) {s : ℝ} (hs : 0 < s),
    ‖product s z‖ ≤ Real.exp (s * |z.im| +
      Real.log 2 * (3 - Real.sqrt (1 + 2 * (s * |z.re|))) / 2)

def norm_densityTransform_le_gevrey : Prop :=
  ∀ (z : ℂ) {s : ℝ} (hs : 0 < s),
    ‖Zeta23.paperFT (originalDensityComplex s) z‖ ≤ Real.exp (s * |z.im| +
      Real.log 2 * (3 - Real.sqrt (1 + 2 * (s * |z.re|))) / 2)

private def headCost (A : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((n+1).factorial : ℝ) / A ^ n

def norm_densityTransform_le_factorial : Prop :=
  ∀ (z : ℂ) {s : ℝ} (hs : 0 < s) (hr : z.re ≠ 0) (N : ℕ),
    ‖Zeta23.paperFT (originalDensityComplex s) z‖ ≤ Real.exp (s * |z.im|) *
      ((N.factorial : ℝ) * ((N+1).factorial : ℝ) / (s * |z.re|) ^ N)

end GevreyExpected
