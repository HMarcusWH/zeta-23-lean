import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35MetricCoreDefs

/-! M35: phase-safe ordered product estimates; no self-adjointness of the
individual normalized factors, no inverse factors, and no spectral theorem.
Uncompiled candidate; the ordered product is the literal M33 recurrence. -/
noncomputable section
open Module
open scoped InnerProductSpace
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- An elementary uniform product price. The exponent is a natural number. -/
theorem m35_one_sub_pow (n : ℕ) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) :
    1-(n:ℝ)*e ≤ (1-e)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    calc
      _ ≤ (1-(n:ℝ)*e)*(1-e) := by
        nlinarith only [show 0≤(n:ℝ)*e^2 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he1)

/-- A common error budget of 1/200 gives relative product error 1/199. -/
theorem m35_product_error_price (n : ℕ) (e : ℝ) (he : 0≤e) (he1 : e≤1)
    (hbudget : (n:ℝ)*e≤1/200) : (1+e)^n-1≤(1/199:ℝ) := by
  have hmin : (199/200:ℝ)≤(1-e)^n := by
    linarith only [m35_one_sub_pow n e he he1,hbudget]
  have hp := pow_le_pow_left₀ (show 0≤(1+e)*(1-e) by positivity)
    (show (1+e)*(1-e)≤1 by nlinarith only [sq_nonneg e]) n
  rw [mul_pow,one_pow] at hp
  have h := (mul_le_mul_of_nonneg_left hmin (pow_nonneg (by linarith : 0≤1+e) n)).trans hp
  linarith only [h]

section Product
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Simultaneous product upper bound and distance from the scalar product.
Zero factors and zero-dimensional domains are permitted. No division by a
factor scalar and no exchange of factor order. -/
theorem m35_ordered_perturbation (S : ℕ → End ℂ W) (c : ℕ → ℂ) (e : ℝ)
    (he : 0≤e) (n i : ℕ)
    (h : ∀ j, i ≤ j → j < i + n → ∀ x : W,
      ‖S j x-c j • x‖≤‖c j‖*e*‖x‖) (x : W) :
    ‖m33OrderedGram S n i x‖≤‖m35OrderedScalar c n i‖*(1+e)^n*‖x‖ ∧
    ‖m33OrderedGram S n i x-m35OrderedScalar c n i • x‖≤
      ‖m35OrderedScalar c n i‖*((1+e)^n-1)*‖x‖ := by
  induction n generalizing i x with
  | zero => simp [m33OrderedGram,m35OrderedScalar]
  | succ n ih =>
    let y := m33OrderedGram S n (i+1) x
    let C := m35OrderedScalar c n (i+1)
    obtain ⟨hu,hd⟩ := ih (i+1) (fun j hj hlt => h j (by omega) (by omega)) x
    change ‖y‖≤‖C‖*(1+e)^n*‖x‖ at hu
    change ‖y-C • x‖≤‖C‖*((1+e)^n-1)*‖x‖ at hd
    have hi := h i le_rfl (by omega) y
    have hSi : ‖S i y‖≤‖c i‖*(1+e)*‖y‖ := calc
      _ ≤ ‖S i y-c i • y‖+‖c i • y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (S i y-c i • y) (c i • y)
      _ ≤ ‖c i‖*e*‖y‖+‖c i‖*‖y‖ := by rw [norm_smul]; exact add_le_add hi le_rfl
      _ = _ := by ring
    have hcoef : 0≤‖c i‖*(1+e) := by positivity
    have hcoef' : 0≤‖c i‖*e := by positivity
    change ‖S i y‖≤‖c i*C‖*(1+e)^(n+1)*‖x‖ ∧
      ‖S i y-(c i*C) • x‖≤‖c i*C‖*((1+e)^(n+1)-1)*‖x‖
    constructor
    · calc
        _ ≤ ‖c i‖*(1+e)*(‖C‖*(1+e)^n*‖x‖) := hSi.trans (mul_le_mul_of_nonneg_left hu hcoef)
        _ = _ := by rw [norm_mul,pow_succ]; ring
    · have hsplit : S i y-(c i*C) • x = (S i y-c i • y)+c i • (y-C • x) := by
        rw [smul_sub,smul_smul]; abel
      rw [hsplit]
      calc
        _ ≤ ‖S i y-c i • y‖+‖c i • (y-C • x)‖ := norm_add_le _ _
        _ ≤ ‖c i‖*e*‖y‖+‖c i‖*(‖C‖*((1+e)^n-1)*‖x‖) := by
          rw [norm_smul]; exact add_le_add hi (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
        _ ≤ ‖c i‖*e*(‖C‖*(1+e)^n*‖x‖)+‖c i‖*(‖C‖*((1+e)^n-1)*‖x‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hu hcoef') le_rfl
        _ = _ := by rw [norm_mul,pow_succ]; ring

/-- Convert an ordered-product error to a literal complex pairing error.
This needs neither completeness nor positivity of the product. -/
theorem m35_pairing_error (A : End ℂ W) (C : ℂ) (e : ℝ)
    (h : ∀ y : W, ‖A y-C • y‖≤‖C‖*e*‖y‖) (x y : W) :
    ‖⟪x,A y⟫_ℂ-C*⟪x,y⟫_ℂ‖≤‖C‖*e*‖x‖*‖y‖ := by
  rw [← inner_smul_right,← inner_sub_right]
  calc
    _ ≤ ‖x‖*‖A y-C • y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(‖C‖*e*‖y‖) := mul_le_mul_of_nonneg_left (h y) (norm_nonneg _)
    _ = _ := by ring
end Product

/-- Reverse triangle inequality in the exact scalar form needed below. -/
theorem m35_norm_price (u v : ℂ) (t : ℝ) (h : ‖u-v‖≤t) :
    ‖v‖-t≤‖u‖ ∧ ‖u‖≤‖v‖+t := by
  have h1 : ‖u‖≤‖u-v‖+‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u-v) v
  have h2 : ‖v‖≤‖u-v‖+‖u‖ := by
    simpa only [sub_add_cancel,norm_sub_rev v u] using norm_add_le (v-u) u
  constructor <;> linarith only [h1,h2,h]

private theorem norm_inner_self_eq_sq {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (u : U) : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_of_nonneg (K := ℂ) (norm_nonneg u)]

section Positive
variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The actual norm-squared pairing is positive, so take absolute values
of the unknown complex scalar. This bypasses spectral assertions about the
ordered product or the phase of each factor. -/
theorem m35_positive_metric_of_pairing (T : W →ₗ[ℂ] V) (C : ℂ) (e : ℝ)
    (h : ∀ x : W, ‖⟪T x,T x⟫_ℂ-C*⟪x,x⟫_ℂ‖≤‖C‖*e*‖x‖^2) :
    ∀ x : W, (1-e)*‖C‖*‖x‖^2≤‖T x‖^2 ∧
      ‖T x‖^2≤(1+e)*‖C‖*‖x‖^2 := by
  intro x
  have H := m35_norm_price _ _ _ (h x)
  simp only [norm_mul, norm_inner_self_eq_sq] at H
  constructor <;> nlinarith only [H.1,H.2]

/-- Obtain a strictly positive common normalization even when the source
space is zero. Injectivity forces a nonzero scalar on a nonzero space. -/
theorem m35_metric_positive_scale (T : W →ₗ[ℂ] V) (hT : Function.Injective T)
    (C : ℂ) (h : ∀ x : W, (198/199:ℝ)*‖C‖*‖x‖^2≤‖T x‖^2 ∧
      ‖T x‖^2≤(200/199:ℝ)*‖C‖*‖x‖^2) :
    ∃ t : ℝ, 0<t ∧ ∀ x : W, (198/199:ℝ)*t*‖x‖^2≤‖T x‖^2 ∧
      ‖T x‖^2≤(200/199:ℝ)*t*‖x‖^2 := by
  by_cases hc : C=0
  · refine ⟨1,by norm_num,?_⟩
    intro x
    have H := (h x).2
    rw [hc,norm_zero,mul_zero,zero_mul] at H
    have hTx : T x=0 := by
      apply norm_eq_zero.mp
      nlinarith only [H,norm_nonneg (T x)]
    have hx : x=0 := hT (by simpa using hTx)
    simp [hx]
  · exact ⟨‖C‖,norm_pos_iff.mpr hc,h⟩

end Positive
end Zeta23Arithmetic.Research.Step4Compression.Continuation
