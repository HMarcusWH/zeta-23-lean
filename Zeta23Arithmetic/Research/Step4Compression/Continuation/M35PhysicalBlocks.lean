import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35ActualOrbitDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35IsotypicReceiverDefs
import Zeta23Arithmetic.Research.Step4Compression.S3.IsotypicDefinitions

/-! Explicit physical-block input of the archived M35 isotypic receiver. -/
noncomputable section
open Module Matrix Finset Fintype Submodule LinearMap
open scoped InnerProductSpace Matrix BigOperators
open scoped Fint
open Zeta23Arithmetic.Research.Step4Compression.S3
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

/-- Explicit outstanding block realization. The underlying action and
metric are the physical ones, and the common block matrices must be
irreducible and pairwise inequivalent. No tail or partial-trace hypothesis.
The candidate split theorem supplies the elementary finite-rank induction;
the exact assembly of all eigenspaces and unitary intertwiners is pending. -/
structure M35PhysicalBlocks where
  coord : D.m35LiftedRows ≃ₗ[ℂ] (Fin D.rowDim → ℂ)
  r : ℕ
  d : Fin r → ℕ
  m : Fin r → ℕ
  idx : (Σ b : Fin r,Fin (d b) × Fin (m b)) ≃ Fin D.rowDim
  theta : ∀ b,Fin (m b)→ℝ
  Q : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ
  U : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ
  blockRep : ∀ b,D.G → Matrix (Fin (d b)) (Fin (d b)) ℂ
  dim_pos : ∀ b,0<d b
  inner_eq : ∀ x y : D.m35LiftedRows, (∑ i,star (coord x i)*coord y i)=⟪x,y⟫_ℂ
  norm_eq : ∀ x : D.m35LiftedRows, ∑ i,‖coord x i‖^2=‖x‖^2
  actual_projection : ∀ s,IsRangeProjection (Q s)
    ((D.projectedPoincare s).range.map ((D.m35LiftEquiv.trans coord).toLinearMap))
  actual_rep : ∀ (s : D.G) (x : D.m35LiftedRows), (U s).mulVecLin (coord x)=coord (D.m35PhysicalRep s x)
  one : U 1=1
  mul : ∀ s t,U (s*t)=U s*U t
  unitary : ∀ s,(U s)ᴴ*U s=1 ∧ U s*(U s)ᴴ=1
  covariance : ∀ s,Q s=U s*Q 1*(U s)ᴴ
  irreducible : ∀ b,MatrixIrreducible (blockRep b)
  inequivalent : ∀ b c,b≠c → MatrixInequivalent (blockRep b) (blockRep c)
  block_matches : ∀ b i s v w,U s (idx ⟨b,(v,i)⟩) (idx ⟨b,(w,i)⟩)=blockRep b s v w
  copy_invariant : ∀ b i s,(U s)ᴴ*m35CopyMask idx b i*U s=m35CopyMask idx b i
  diagonal : ∀ a b : (Σ c : Fin r,Fin (d c) × Fin (m c)),
    averageProjection Q (idx a) (idx b)=if a=b then (theta a.1 a.2.2:ℂ) else 0
  energy_diagonal : ∀ z : D.m35LiftedRows,
    (∑ s : D.G,‖(((D.projectedPoincare s).range).map D.m35LiftMap).starProjection z‖^2)/(Fintype.card D.G:ℝ)=
      ∑ j,theta (idx.symm j).1 (idx.symm j).2.2*‖coord z j‖^2

end Data
