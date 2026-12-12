import Zeta23.Step4Compression.Native.S5.Targets
import Zeta23.OPICAFollowup.NativeSourceFamily

noncomputable section
open Real MeasureTheory Set Finset Polynomial
open scoped BigOperators
open Zeta23.OPICAFollowup
namespace Zeta23.Step4Compression.Native.S5

private theorem shifted_polynomial_degree (p : Polynomial ℝ) (t : ℝ) :
    (p.comp (Polynomial.C t-Polynomial.X)).natDegree ≤ p.natDegree := by
  calc
    _ ≤ p.natDegree*(Polynomial.C t-Polynomial.X).natDegree := Polynomial.natDegree_comp_le
    _ ≤ p.natDegree*1 := Nat.mul_le_mul_left _
      ((Polynomial.natDegree_sub_le _ _).trans (by simp))
    _ = _ := Nat.mul_one _

private theorem polynomial_moment (j : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ j+1) (r : ℝ)
    (hr : r=1/2 ∨ r= -1/2) :
    Integrable (fun v : ℝ=>sourceOrderFamily j v * exp (r*v)*p.eval v) ∧
    (∫ v : ℝ, sourceOrderFamily j v * exp (r*v)*p.eval v)=0 := by
  classical
  let f (k : ℕ) (v : ℝ) := p.coeff k*(v^k*exp (r*v)*sourceOrderFamily j v)
  have hi (k : ℕ) : Integrable (f k) :=
    (sourceWeightedMoment_integrable (sourceFamily_contDiff j).continuous
      (sourceFamily_hasCompactSupport j) k r).const_mul _
  have he : (fun v : ℝ=>sourceOrderFamily j v*exp (r*v)*p.eval v) =
      fun v=>∑ k ∈ p.support,f k v := by
    funext v
    rw [Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [f]
    ring
  rw [he]
  refine ⟨integrable_finset_sum _ (fun k _=>hi k),?_⟩
  rw [integral_finsetSum _ (fun k _=>hi k)]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k<j+2 := by
    have := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
    omega
  have hm := sourceFamily_elementary_moments j k hk'
  have hz : sourceWeightedMoment k r (sourceOrderFamily j)=0 := by
    rcases hr with rfl|rfl
    · exact hm.1
    · exact hm.2
  dsimp [f]
  rw [integral_const_mul]
  change p.coeff k*sourceWeightedMoment k r (sourceOrderFamily j)=0
  rw [hz,mul_zero]

private theorem shifted_mode (j : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ j+1)
    (r t : ℝ) (hr : r=1/2 ∨ r= -1/2) :
    Integrable (fun v : ℝ=>sourceOrderFamily j v*exp (r*(t-v))*p.eval (t-v)) ∧
    (∫ v : ℝ,sourceOrderFamily j v*exp (r*(t-v))*p.eval (t-v))=0 := by
  let q := p.comp (Polynomial.C t-Polynomial.X)
  have hq : q.natDegree ≤ j+1 := (shifted_polynomial_degree p t).trans hp
  have hneg : -r=1/2 ∨ -r= -1/2 := by
    rcases hr with rfl|rfl
    · right; ring
    · left; ring
  obtain ⟨hi,hz⟩ := polynomial_moment j q hq (-r) hneg
  have he : (fun v : ℝ=>sourceOrderFamily j v*exp (r*(t-v))*p.eval (t-v)) =
      fun v=>exp (r*t)*(sourceOrderFamily j v*exp ((-r)*v)*q.eval v) := by
    funext v
    rw [show r*(t-v)=r*t+(-r)*v by ring,Real.exp_add]
    simp only [q,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
    ring
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hz,mul_zero]

/-- Every permitted background is killed by the original finite-order
source. The substitution t-v is polynomial composition of degree at most
one, so no additional moments or adaptive degree enter the proof. -/
theorem background_killed_by_source (j : ℕ) (B : ℝ→ℝ)
    (_hj : 1 ≤ j) (hB : background j B) (t : ℝ) :
    (∫ v : ℝ,sourceOrderFamily j v*B (t-v))=0 := by
  obtain ⟨p,q,hp,hq,hB⟩ := hB
  obtain ⟨hi,hz⟩ := shifted_mode j p hp (1/2) t (Or.inl rfl)
  obtain ⟨hi',hz'⟩ := shifted_mode j q hq (-1/2) t (Or.inr rfl)
  have he : (fun v : ℝ=>sourceOrderFamily j v*B (t-v)) =
      fun v=>sourceOrderFamily j v*exp ((1/2)*(t-v))*p.eval (t-v)+
        sourceOrderFamily j v*exp ((-1/2)*(t-v))*q.eval (t-v) := by
    funext v
    rw [hB]
    rw [show (1/2:ℝ)*(t-v)=(t-v)/2 by ring,
      show (-1/2:ℝ)*(t-v)= -(t-v)/2 by ring]
    ring
  rw [he,integral_add hi hi',hz,hz',add_zero]

end Zeta23.Step4Compression.Native.S5
