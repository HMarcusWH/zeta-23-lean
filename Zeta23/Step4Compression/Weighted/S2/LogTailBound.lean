import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Explicit logarithmic tail by finite telescoping.
These two unchanged elementary bodies were first checked in an isolated
prototype. The retrospective literal expectation was committed before this
canonical promotion. No prototype receipt qualifies this new module until a
fresh source-bound run checks its named exports. -/

noncomputable section
open Real
open scoped BigOperators
namespace Zeta23.Step4Compression.Weighted.S2

theorem log_tail_step {A x : ℝ} (hA : 1 ≤ A) (hx : 5 ≤ x) :
    Real.log (A*(x+6))/x^2 ≤
      (Real.log (A*(x+5))+1)/(x-1) -
      (Real.log (A*(x+6))+1)/x := by
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have h5 : 0 < x+5 := by linarith
  have h6 : 0 < x+6 := by linarith
  have hlog0 : 0 ≤ Real.log (A*(x+5)) := by
    apply Real.log_nonneg
    nlinarith
  have hd : Real.log (A*(x+6))-Real.log (A*(x+5)) ≤ 1/(x+5) := by
    rw [← Real.log_div (mul_pos hA0 h6).ne' (mul_pos hA0 h5).ne']
    have he : A*(x+6)/(A*(x+5))=(x+6)/(x+5) := by field_simp <;> ring
    rw [he]
    have h := Real.log_le_sub_one_of_pos (div_pos h6 h5)
    have he' : (x+6)/(x+5)-1=1/(x+5) := by field_simp <;> ring
    rwa [he'] at h
  apply (div_le_iff₀ (sq_pos_of_pos hx0)).mpr
  have hd' : (Real.log (A*(x+6))-Real.log (A*(x+5)))*(x+5) ≤ 1 :=
    (le_div_iff₀ h5).mp hd
  have hbase : 0 ≤ Real.log (A*(x+5))*(x+5) := mul_nonneg hlog0 h5.le
  have hscale : 0 ≤ (x^2-1)*(1-
      (Real.log (A*(x+6))-Real.log (A*(x+5)))*(x+5)) :=
    mul_nonneg (by nlinarith) (by linarith)
  have hclaim : 0 ≤ (Real.log (A*(x+5))+1)*x^2*(x+5) -
      (Real.log (A*(x+6))+1)*x*(x-1)*(x+5) -
      Real.log (A*(x+6))*(x-1)*(x+5) := by
    nlinarith [hbase,hscale]
  have he : ((Real.log (A*(x+5))+1)/(x-1) -
      (Real.log (A*(x+6))+1)/x) * x^2 =
      ((Real.log (A*(x+5))+1)*x^2 -
        (Real.log (A*(x+6))+1)*x*(x-1))/(x-1) := by
    field_simp
  rw [he]
  apply (le_div_iff₀ hx1).mpr
  apply (mul_le_mul_iff_left₀ h5).mp
  nlinarith [hclaim]

theorem log_tail_partial {A : ℝ} (hA : 1 ≤ A) (N k : ℕ) (hN : 5 ≤ N) :
    ∑ i ∈ Finset.range k, Real.log (A*((N+i:ℕ)+6)) / ((N+i:ℕ):ℝ)^2 ≤
      (Real.log (A*((N:ℝ)+5))+1)/((N:ℝ)-1) := by
  let u : ℕ → ℝ := fun i =>
    (Real.log (A*(((N+i:ℕ):ℝ)+5))+1)/(((N+i:ℕ):ℝ)-1)
  have hstep (i : ℕ) :
      Real.log (A*(((N+i:ℕ):ℝ)+6))/((N+i:ℕ):ℝ)^2 ≤ u i-u (i+1) := by
    have hn' : 5 ≤ ((N+i:ℕ):ℝ) := by exact_mod_cast (show 5 ≤ N+i by omega)
    have h := log_tail_step hA hn'
    have he5 : (((N+(i+1):ℕ):ℝ)+5)=((N+i:ℕ):ℝ)+6 := by push_cast; ring
    have he1 : (((N+(i+1):ℕ):ℝ)-1)=((N+i:ℕ):ℝ) := by push_cast; ring
    dsimp only [u]
    rw [he5,he1]
    exact h
  have hu0 : 0 ≤ u k := by
    have hn' : 5 ≤ ((N+k:ℕ):ℝ) := by exact_mod_cast (show 5 ≤ N+k by omega)
    have hl : 0 ≤ Real.log (A*(((N+k:ℕ):ℝ)+5)) :=
      Real.log_nonneg (by nlinarith)
    exact div_nonneg (by linarith) (by linarith)
  calc _ ≤ ∑ i ∈ Finset.range k, (u i-u (i+1)) :=
      Finset.sum_le_sum fun i _ => hstep i
    _ = u 0-u k := Finset.sum_range_sub' u k
    _ ≤ _ := by dsimp [u] at *; simpa using sub_le_self (u 0) hu0


end Zeta23.Step4Compression.Weighted.S2
