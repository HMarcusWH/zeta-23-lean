import Mathlib.Algebra.Module.Submodule.Pointwise

/-! Scalar comparison for a truncated image lattice.  This uses only module
operations; neither a discrete valuation nor a choice of uniformizer occurs.
It is consumed by the actual marked-column physical filtration in M48. -/

open scoped Pointwise

namespace Zeta23.Step4Compression.Common

/-- Moving from the image modulo `p^a` to the image modulo `p^j` costs at most
`j-a` scalar powers.  The image summand need not split or admit a retraction. -/
theorem pow_sub_smul_mem_truncated_image {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (A B : Submodule R V) (p : R)
    {a j : ℕ} (ha : a ≤ j) (x : V) (hx : x ∈ B ⊔ p ^ a • A) :
    p ^ (j - a) • x ∈ B ⊔ p ^ j • A := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists v (p ^ a) A).mp hv
  rw [smul_add, smul_smul, ← pow_add, Nat.sub_add_cancel ha]
  exact Submodule.add_mem_sup (B.smul_mem _ hu) ⟨w, hw, rfl⟩

end Zeta23.Step4Compression.Common
