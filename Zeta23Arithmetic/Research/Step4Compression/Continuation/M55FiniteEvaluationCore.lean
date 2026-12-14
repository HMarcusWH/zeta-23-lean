import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! M55 generic finite evaluation core.
A common list of complex summands can be tested at any family of embeddings.
Do not replace an ultrametric bound by a cardinality-priced triangle bound. -/
noncomputable section
open scoped BigOperators Pointwise
open Finset Set Real
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

def M55Phase (w : ℂ) : Prop := w = 0 ∨ IsOfFinOrder w

theorem m55_phase_mul (w v : ℂ) (hw : M55Phase w) (hv : M55Phase v) :
    M55Phase (w*v) := by
  rcases hw with hw | hw
  · left; simp [hw]
  rcases hv with hv | hv
  · left; simp [hv]
  exact Or.inr (hw.mul hv)

theorem m55_phase_norm {F : Type*} [NormedField F] (σ : ℂ →+* F)
    (w : ℂ) (hw : M55Phase w) : ‖σ w‖ ≤ 1 := by
  rcases hw with hw | hw
  · simp [hw]
  exact (σ.isOfFinOrder hw).norm_eq_one.le

/-- A phase does not increase a test on a scaled terminal pairing. -/
theorem m55_scaled_phase_bound {F : Type*} [NormedField F] (σ : ℂ →+* F)
    (M w a : ℂ) (R : ℝ) (hw : M55Phase w) (ha : ‖σ (M*a)‖ ≤ R) :
    ‖σ (M*(w*a))‖ ≤ R := by
  rw [show M*(w*a)=w*(M*a) by ring, map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (m55_phase_norm σ w hw)).trans ha

/-- For any finite family of actual terms, the ordinary triangle price. -/
theorem m55_finite_arch_bound {F : Type*} [NormedField F]
    {J : Type*} [Fintype J] (σ : ℂ →+* F) (M : ℂ) (a : J → ℂ) (R : ℝ)
    (h : ∀ i, ‖σ (M*a i)‖ ≤ R) :
    ‖σ (M*(∑ i, a i))‖ ≤ (Fintype.card J : ℝ)*R := by
  classical
  rw [Finset.mul_sum, map_sum]
  calc
    _ ≤ ∑ i, ‖σ (M*a i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : J, R := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

/-- Use the strong triangle inequality for a local test. No number-of-terms factor. -/
theorem m55_finite_ultra_bound {F : Type*} [NormedField F]
    (hmax : ∀ x y : F, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {J : Type*} (s : Finset J) (a : J → F) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i ∈ s, ‖a i‖ ≤ R) : ‖∑ i ∈ s, a i‖ ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (hmax _ _).trans
      apply max_le
      · exact h i (Finset.mem_insert_self _ _)
      · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The same complex list may be evaluated with a different scale at every
embedding, including an arbitrarily indexed family of local fields. -/
theorem m55_finite_local_bound {F : Type*} [NormedField F]
    {J : Type*} [Fintype J] (σ : ℂ →+* F) (M : ℂ) (a : J → ℂ) (R : ℝ)
    (hmax : ∀ x y : F, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (hR : 0 ≤ R)
    (h : ∀ i, ‖σ (M*a i)‖ ≤ R) : ‖σ (M*(∑ i, a i))‖ ≤ R := by
  classical
  rw [Finset.mul_sum, map_sum]
  exact m55_finite_ultra_bound hmax Finset.univ _ R hR (fun i _ => h i)

/-- An intersection envelope needs no finite index set of tests. -/
def M55Envelope {I : Type*} (F : I → Type*) [∀ i, NormedField (F i)]
    (σ : ∀ i, ℂ →+* F i) (M : I → ℂ) (R : I → ℝ) : Set ℂ :=
  {a | ∀ i, ‖σ i (M i*a)‖ ≤ R i}

theorem m55_envelope_phase {I : Type*} (F : I → Type*) [∀ i, NormedField (F i)]
    (σ : ∀ i, ℂ →+* F i) (M : I → ℂ) (R : I → ℝ)
    (w a : ℂ) (hw : M55Phase w) (ha : a ∈ M55Envelope F σ M R) :
    w*a ∈ M55Envelope F σ M R := by
  intro i
  exact m55_scaled_phase_bound (σ i) (M i) w a (R i) hw (ha i)

/-- `n • A` here is pointwise set addition, NOT scalar multiplication of values. -/
theorem m55_unpack_sum (A : Set ℂ) (n : ℕ) (p : ℂ) (hp : p ∈ n • A) :
    ∃ a : Fin n → ℂ, (∀ i, a i ∈ A) ∧ p = ∑ i, a i := by
  obtain ⟨a, ha, heq⟩ := Set.mem_nsmul_iff_sum.1 hp
  exact ⟨a,ha,heq.symm⟩

/-- A trace is stronger than a family of separate norm bounds. Its list is
selected before all test fields, embeddings, denominators and radii. -/
theorem m55_trace_joint_bounds {I : Type*} (F : I → Type*) [∀ i, NormedField (F i)]
    (σ : ∀ i, ℂ →+* F i) (M : I → ℂ) (R : I → ℝ)
    (n : ℕ) (p : ℂ) (a : Fin n → ℂ) (hp : p = ∑ j, a j)
    (ha : ∀ j, a j ∈ M55Envelope F σ M R) (hR : ∀ i, 0 ≤ R i) :
    (∀ i, ‖σ i (M i*p)‖ ≤ (n:ℝ)*R i) ∧
    (∀ i, (∀ x y : F i, ‖x+y‖ ≤ max ‖x‖ ‖y‖) → ‖σ i (M i*p)‖ ≤ R i) := by
  subst p
  constructor
  · intro i
    simpa using m55_finite_arch_bound (σ i) (M i) a (R i) (fun j => ha j i)
  · intro i hmax
    exact m55_finite_local_bound (σ i) (M i) a (R i) hmax (hR i) (fun j => ha j i)

/-- The order n=4m+2m² and 4m+2 propagation/count factors. -/
theorem m55_order_budget (m : ℕ) (x : ℝ) (hx : 2 ≤ x) (hm : (m:ℝ)^2 ≤ 4*x) :
    (2*(m:ℝ)^2+8*m+2) ≤ 25*x := by
  have hx0 : 0 ≤ x := by linarith
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  have hmx : (m:ℝ) ≤ 2*x := by
    by_contra! hn
    have hprod := mul_pos (sub_pos.mpr hn) (show 0 < (m:ℝ)+2*x by positivity)
    have hx2 := mul_nonneg (show 0≤x-1 by linarith) hx0
    nlinarith only [hprod,hx2,hm]
  nlinarith only [hm,hmx,hx]

/-- Pay the ordinary triangle factor and both chain norm factors. -/
theorem m55_paid_arch_count (J n m : ℕ) (G B₀ B₁ H : ℝ)
    (hG : 0≤G) (hJ : (J:ℝ)≤G^(n+2*m+1))
    (hH : H≤(J:ℝ)*(G^(2*m+1)*sqrt B₀*sqrt B₁)) :
    H≤G^(n+4*m+2)*sqrt B₀*sqrt B₁ := by
  calc
    _ ≤ (J:ℝ)*(G^(2*m+1)*sqrt B₀*sqrt B₁) := hH
    _ ≤ G^(n+2*m+1)*(G^(2*m+1)*sqrt B₀*sqrt B₁) := by gcongr
    _ = _ := by
      rw [show n+4*m+2=(n+2*m+1)+(2*m+1) by omega,pow_add]
      ring

/-- A 25 x^100 b² total logarithmic envelope suffices for the source order
when the common primitive cap G=exp(x^99 b²) has been proved. -/
theorem m55_logarithmic_price (m : ℕ) (x b : ℝ) (hx : 2≤x)
    (hm : (m:ℝ)^2≤4*x) :
    (exp (x^99*b^2))^(2*m*m+8*m+2) ≤ exp (25*x^100*b^2) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have h := mul_le_mul_of_nonneg_right (m55_order_budget m x hx hm)
    (show 0≤x^99*b^2 by positivity)
  calc
    _ = (2*(m:ℝ)^2+8*m+2)*(x^99*b^2) := by ring
    _ ≤ 25*x*(x^99*b^2) := h
    _ = _ := by ring


end Zeta23Arithmetic.Research.Step4Compression.Continuation
