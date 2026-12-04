import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55TwoSidedHandoff

/-! Explicit separation of tidy support, class count, chain propagation and
branching factor. Source-specific tuple/class caps are explicit in the
receivers; the report derives their source inequalities on paper. -/
noncomputable section
open Real Fintype Finset Data Parameters
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Literal class count product: one chain contributes m+1, the other m.
No bound on the number of local embeddings is used here. -/
theorem m55_actual_count_bound {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist)
    (N n : ℕ) (G : ℝ) (hG : 0 ≤ G) (hN : (N:ℝ) ≤ G^n)
    (hclass : ∀ z j, j ≤ D.m →
      (Nat.card (StdClasses (D.endLevel ϑ z j)):ℝ) ≤ G) :
    (D.M55TermCount ϑ N:ℝ) ≤ G^(n+2*D.m+1) := by
  classical
  have hc z : (∏ j ∈ range (D.m+(!z).toNat),
      (Nat.card (StdClasses (D.endLevel ϑ z j)):ℝ)) ≤ G^(D.m+(!z).toNat) := by
    calc
      _ ≤ ∏ _j ∈ range (D.m+(!z).toNat), G := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro j hj
        apply hclass
        have hj' := Finset.mem_range.mp hj
        cases z <;> simp at hj' <;> omega
      _ = _ := by simp
  unfold Data.M55TermCount
  push_cast
  have hcf := hc false
  have hct := hc true
  simp at hcf hct
  calc
    _ = (N:ℝ)*(∏ j ∈ range (D.m+1), (Nat.card (StdClasses (D.endLevel ϑ false j)):ℝ))*
      (∏ j ∈ range D.m, (Nat.card (StdClasses (D.endLevel ϑ true j)):ℝ)) := by
        simp [Fintype.prod_bool]; ring
    _ ≤ G^n*G^(D.m+1)*G^D.m := by gcongr
    _ = _ := by
      rw [← pow_add,← pow_add]
      congr 1; omega


end Zeta23Arithmetic.Research.Step4Compression.Continuation
