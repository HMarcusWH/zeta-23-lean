import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

/-! The exact finite coordinate mask for a labelled irreducible copy. -/

noncomputable section

open Matrix Finset

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Copy mask on the genuine repeated coordinates. -/
def m35CopyMask {r D : ℕ} {d m : Fin r → ℕ}
    (e : (Σ b : Fin r,Fin (d b) × Fin (m b)) ≃ Fin D)
    (b : Fin r) (i : Fin (m b)) : Matrix (Fin D) (Fin D) ℂ := by
  classical
  exact Matrix.diagonal (fun j=>if j ∈ Finset.univ.image (fun v : Fin (d b)=>e ⟨b,(v,i)⟩) then 1 else 0)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
