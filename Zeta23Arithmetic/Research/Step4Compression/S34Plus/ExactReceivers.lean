import Zeta23Arithmetic.Research.Step4Compression.Continuation.HybridCompletionSuppliers
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.FullClosure

/-! Project the full quotient, both covolume bounds and the scalar budget
from one actual family. The hybrid arithmetic uses the attributed marked and
level-prime local index estimates. -/
noncomputable section
open Module Parameters LevelPlaces.LevelForm
namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The selected short and long inequalities hold on the same integral family
and use its own fitted twists and the same index and quotient price. -/
theorem joint_covolume_receipt_exact (P : Parameters) (D : Data P) :
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ J Q g : ℝ),
      0 < n ∧ n+k = D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      FullQuotientCompletion D n k y V δ Q g ∧
      V+2*δ ≤ n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)+J ∧
      D.rowDim*(D.mainHeight-2*(D.logB*D.budget)) ≤ V+2*δ+Q+k*g ∧
      (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+J+Q+k*g-k*D.mainHeight ≤
        n*(D.logB^2*D.budget) := by
  obtain ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hs,hw,hbudget⟩ :=
    shared_targets_via_m48_hybrid.2.2.2.2.2.2.2 P D
  have hl := lower_of_height_receipt D V δ (Q+k*g)
    (full_quotient_height_receipt P D n k y V δ Q g hw)
  exact ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hw,hs,by linarith only [hl],hbudget⟩

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
