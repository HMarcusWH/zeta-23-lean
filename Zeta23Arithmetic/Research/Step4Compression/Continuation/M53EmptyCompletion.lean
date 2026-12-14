import Zeta23Arithmetic.Research.Step4Compression.Continuation.M53PeriodCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightReceipts

/-! Empty complement branch: no construction of the period-generator span.
The retained fit family, pairing, reciprocal volume, and determinant
receivers remain dependencies. Candidate source, uncompiled. -/
noncomputable section
open Real Matrix Module Parameters LevelPlaces.LevelForm
open scoped Matrix BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

/-- A full-rank fixed prefix can be completed with Fin 0 and period 1.
No gridPeriod_climb or crude row proof value is explicitly invoked. -/
theorem m53_empty_fixed_completion (D : Data P) (n : ℕ) (y : Fin n → D.rows)
    (V δ : ℝ) (hi : LinearIndependent ℂ y) (hn : D.rowDim=n)
    (hI : D.IndexLe y δ) (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    ∃ w : M49FixedCompletion D n y V δ, w.k=0 := by
  classical
  obtain ⟨θ,hfit⟩ := exists_isFitFamily D
  obtain ⟨e,he,hindex⟩ := hI
  let w : M49FixedCompletion D n y V δ :=
    { k:=0, z:=Fin.elim0, period:=1,
      period_cost:=fun θ hfit => (Data.CostsSquares.one (D:=D) θ hfit).mono
        (by simp only [Nat.cast_zero, zero_mul]; positivity) (fun _ => le_rfl),
      generator:=Fin.elim0,
      generator_eq:=fun i => Fin.elim0 i,
      generator_integral:=fun i => Fin.elim0 i,
      generator_norm:=fun i => Fin.elim0 i,
      θ:=θ, fit:=hfit, e:=e, sum_e:=he, prefix_index:=hindex,
      independent:=m53_empty_append y Fin.elim0 hi,
      dim_eq:=by simpa using hn, prefix_cov:=hy }
  exact ⟨w,rfl⟩

/-- The direct Fischer/paired-height receiver charges no complement
price when k=0, even though its generic g parameter is nonzero. -/
theorem m53_full_rank_lower (D : Data P) (n : ℕ) (y : Fin n → D.rows)
    (V δ : ℝ) (hi : LinearIndependent ℂ y) (hn : D.rowDim=n)
    (hI : D.IndexLe y δ) (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ := by
  obtain ⟨w,hk⟩ := m53_empty_fixed_completion D n y V δ hi hn hI hy
  have h := m49_paired_lower w
  simpa [m49Q,hk] using h

end Zeta23Arithmetic.Research.Step4Compression.Continuation
