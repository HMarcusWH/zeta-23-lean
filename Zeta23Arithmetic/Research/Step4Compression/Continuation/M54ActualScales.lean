import Zeta23Arithmetic.Research.Step4Compression.Continuation.M54DualPriceCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M53PriceCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletion

/-! Actual admissible-scale instantiation. The source box estimate and
hookNumber_le remain retained arithmetic/representation inputs. -/
noncomputable section
open Real Fintype Finset Matrix Module Space Data Parameters
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

/-- Literal log scale inequality used in the near-quadratic bound. -/
theorem m54_data_clock (D : Data P) : (1000000000000:ℝ)*D.logX ≤ D.logB := by
  linarith [D.scale.2.2.1,D.scale.2.2.2.1]

/-- The exact source box cap and hook bound yield the desired exponential.
No reliance on a crude row-height theorem. -/
theorem m54_actual_hook (D : Data P) :
    (hookNumber (D.endWeightData false).1 (rankAt (D.Y D.m)):ℝ) ≤
      exp (D.x^99*D.b^2) := by
  let L : ℕ := D.b₁*D.r^4
  have hL : 0<L := by
    have h : 1≤L := by dsimp [L]; exact D.nat_le_of_hasLogBound
    omega
  have hx : 2≤D.x := D.le_of_hasLogBound
  have hb : 0<D.b := Real.exp_pos _
  have hbox : (L:ℝ)≤D.b*D.x^21 := by dsimp [L]; exact D.le_of_hasLogBound
  have hX : 0≤D.logX := by
    have h := Real.one_le_exp_iff.mp (show 1≤exp D.logX by change 1≤D.x; linarith)
    exact h
  have hclock := m54_data_clock D
  have hlog : Real.log (L:ℝ)≤2*D.b := calc
    _ ≤ Real.log (D.b*D.x^21) := Real.log_le_log (by exact_mod_cast hL) hbox
    _ = D.logB+21*D.logX := by
      rw [Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_pow]
      simp [Data.b,Data.x]
    _ ≤ 2*D.logB := by linarith only [hX,hclock]
    _ ≤ 2*D.b := by linarith [Real.add_one_le_exp D.logB]
  have hH : (hookNumber (D.endWeightData false).1 (rankAt (D.Y D.m)):ℝ) ≤ ((L:ℝ)^L)^3 := by
    choose a b _ using boxes_endWeightData_le (D:=D)
    exact_mod_cast (hookNumber_le (by exact b false zero_le))
  exact m54_hook_bound L _ D.x D.b hL hx hb hH hbox hlog

/-- Isolate the square cost from the retained M25 comparison rather than
bounding it by the entire old per-row price. -/
theorem m54_square_cost_le (D : Data P) : m49G D≤240*D.b := by
  have hx : 0<D.x := Real.exp_pos _
  have hX : 0≤D.logX := by
    have h : 2≤D.x := D.le_of_hasLogBound
    exact Real.one_le_exp_iff.mp (show 1≤exp D.logX by change 1≤D.x; linarith)
  have hm : (D.m:ℝ)^2≤4*D.x := calc
    _ ≤ (2*exp (D.logX/2))^2 := pow_le_pow_left₀ (by positivity) D.m_mem.2 2
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul]
      have he : (2:ℝ)*(D.logX/2)=D.logX := by ring
      norm_num [Data.x,he]
  have ht : (D.t:ℝ)≤15*D.x^5 := by
    dsimp [Data.t,Data.x]
    push_cast
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [D.r_mem.2]
  have hxpow : D.x^1005≤D.b := by
    change (exp D.logX)^1005≤exp D.logB
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [hX,m54_data_clock D]
  dsimp [m49G]
  push_cast
  calc
    _ = 4*(D.m:ℝ)^2*(D.t:ℝ)*D.x^999 := by ring
    _ ≤ 4*(4*D.x)*(15*D.x^5)*D.x^999 := by gcongr
    _ = 240*D.x^1005 := by ring
    _ ≤ _ := by gcongr

/-- Exact first-scale price, expressed without rpow to avoid a cast ambiguity. -/
theorem m54_actual_price (D : Data P) :
    D.x^99+3*D.x^200*D.b^2+m49G D ≤
      D.b^2*exp ((202/1000000000000:ℝ)*D.logB) := by
  exact (m53_price_four D.x D.b (m49G D) D.le_of_hasLogBound D.le_of_hasLogBound
    (m54_square_cost_le D)).trans (m54_clock_price D.logX D.logB D.le_of_hasLogBound (m54_data_clock D))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
