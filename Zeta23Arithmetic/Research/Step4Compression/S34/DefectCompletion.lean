import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S34.JointCompletion

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- Turn the actual same-family full-Gram price into the height receipt. -/
theorem full_defect_height_receipt
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows)
    (V δ K J : ℝ) (h : FullDefectCompletion D n k y V δ K J) :
    HeightReceipt D V δ (k*K+J) := by
  obtain ⟨z,θ,γ,e,Q,g,Λ,hu,hi,hk,hfit,hz,hzθ,hrec,hy,hfull,hprice,hγ0,hγ,he,w,l⟩ := h
  have hf := S4Q.heightLe_volume_rows_of_quotient_receipt P D n k y z V Q δ g
    θ γ e Λ hu hi hk hfull hγ0 hγ he w l
  exact ⟨θ,hfit,hz,hzθ,hrec,hf.mono (by linarith only [hprice]) (fun ι=>le_rfl)⟩

theorem full_defect_short_bound
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows)
    (V δ K J : ℝ) (h : FullDefectCompletion D n k y V δ K J) :
    ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ≤exp V := by
  obtain ⟨z,θ,γ,e,Q,g,Λ,hu,hi,hk,hfit,hz,hzθ,hrec,hy,hfull,hprice,hγ0,hγ,he,w,l⟩ := h
  exact hy

theorem defect_receipt_of_full_witness
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows)
    (V δ K J : ℝ) (h : DefectHeightWitness D n k y V δ K J)
    (hb : (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+J+k*(K-D.mainHeight)≤
        n*(D.logB^2*D.budget)) :
    DefectReceipt D := by
  obtain ⟨hn,hk,hi,hI,hs,hfull⟩ := h
  exact ⟨n,k,y,V,δ,K,J,hn,hk,hi,hI,
    full_defect_short_bound P D n k y V δ K J hfull,hs,
    full_defect_height_receipt P D n k y V δ K J hfull,hb⟩

theorem defect_supplier_of_full_receipts (h : FullDefectSupplier) : DefectSupplier := by
  intro P D
  obtain ⟨n,k,y,V,δ,K,J,hw,hb⟩ := h P D
  exact defect_receipt_of_full_witness P D n k y V δ K J hw hb

theorem star_of_joint_coverage_defect_budget
    (P : Parameters) (D : Data P) (h : JointDefectReceipt D) : StarBound D := by
  obtain ⟨μ,r,ε,hcov,t,n,k,y,V,δ,K,J,ht,hw,hrank,hy,hbig,hδ,hb⟩ := h
  have hbudget := joint_scale_tolerance_receiver P D n k t.card r ε δ K J
    hw.1 hw.2.1 hbig hδ hb
  exact star_of_defect_receipt D
    (defect_receipt_of_full_witness P D n k y V δ K J hw hbudget)

theorem rh_of_joint_coverage_defect_supplier
    (h : JointDefectSupplier) : RiemannHypothesis :=
  rh_of_star_supply (fun P D=>star_of_joint_coverage_defect_budget P D (h P D))

end Zeta23Arithmetic.Research.Step4Compression.S34
