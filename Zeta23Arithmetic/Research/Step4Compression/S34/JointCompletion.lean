import Zeta23Arithmetic.Research.Step4Compression.S34.JointCoverage
import Zeta23Arithmetic.Research.Step4Compression.S4Q.ActualHeight
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameReceivers

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- The actual uniform Schur price is first converted to a full covolume
bound, then the two local recombinations are applied. Nothing asserts that
an arbitrary complex automorphism preserves the Hilbert metric. -/
theorem full_quotient_height_receipt
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n→D.rows)
    (V δ Q g : ℝ) (h : FullQuotientCompletion D n k y V δ Q g) :
    HeightReceipt D V δ (Q+k*g) := by
  obtain ⟨z,θ,γ,e,Λ,hu,hi,hk,hfit,hz,hzθ,hrec,hy,hQ,hγ0,hγ,he,w,l⟩ := h
  have hfull := (S4Q.covolumeSq_append_le_of_quotient P D n k y z V Q hy hQ).1
  have hf := S4Q.heightLe_volume_rows_of_quotient_receipt P D n k y z V Q δ g
    θ γ e Λ hu hi hk hfull hγ0 hγ he w l
  exact ⟨θ,hfit,hz,hzθ,hrec,by convert hf using 1 <;> ring⟩

theorem full_quotient_short_bound
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n→D.rows)
    (V δ Q g : ℝ) (h : FullQuotientCompletion D n k y V δ Q g) :
    ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp V := by
  obtain ⟨z,θ,γ,e,Λ,hu,hi,hk,hfit,hz,hzθ,hrec,hy,hQ,hγ0,hγ,he,w,l⟩ := h
  exact hy

theorem star_of_joint_coverage_quotient_budget
    (P : Parameters) (D : Data P) (h : JointQuotientReceipt D) :
    StarBound D := by
  obtain ⟨μ,r,ε,hcov,t,n,k,y,V,δ,Q,g,ht,hn,hk,hi,hrank,hy,hbig,hδ,hI,hs,hfull,hbudget⟩ := h
  have hk' : (n:ℝ)+k=D.rowDim := by exact_mod_cast hk
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hb := (quotient_joint_budget_rewrite n D.rowDim k D.mainHeight
    (D.logB*D.budget) δ Q g (D.logB^2*D.budget) hk' hn').mpr
    (by simpa only [sub_sub] using hbudget)
  exact star_of_quotient_receipt D
    ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,
      full_quotient_short_bound P D n k y V δ Q g hfull,hs,
      full_quotient_height_receipt P D n k y V δ Q g hfull,hb⟩

theorem rh_of_joint_coverage_quotient_supplier
    (h : JointQuotientSupplier) : RiemannHypothesis :=
  rh_of_star_supply (fun P D=>star_of_joint_coverage_quotient_budget P D (h P D))

/-- Full same-family completion version of the quotient supplier receiver. -/
theorem quotient_supplier_of_full_receipts (h : FullQuotientSupplier) :
    QuotientSupplier := by
  intro P D
  obtain ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,hs,hfull,hbudget⟩ := h P D
  exact ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,
    full_quotient_short_bound P D n k y V δ Q g hfull,hs,
    full_quotient_height_receipt P D n k y V δ Q g hfull,hbudget⟩

theorem aggregate_supplier_of_full_receipts (h : FullAggregateSupplier) :
    AggregateSupplier := by
  intro P D
  obtain ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hs,hfull,hbudget⟩ := h P D
  exact ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,
    full_quotient_short_bound P D n k y V δ Q g hfull,hs,
    full_quotient_height_receipt P D n k y V δ Q g hfull,hbudget⟩

end Zeta23Arithmetic.Research.Step4Compression.S34
