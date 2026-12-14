import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer

/-! Independent literal expectation for the actual joint translate map.
All products and scalar rings are expanded here; no R3 candidate is imported.
The source quotient is represented as the image of A in an ambient quotient,
so this statement never assumes K + ker F lies inside A. -/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace R3B051B052Expected

def markedFamilyQuotientFiltration : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    {n : ℕ} (s : Fin n → D.G),
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    let A : Submodule embValRing (Fin n → D.ramifiedColumns) :=
      Submodule.pi Set.univ (fun _ =>
        (Data.integralColumns (D := D)).comap
          (D.ramifiedColumns.subtype.restrictScalars embValRing))
    let K : Submodule embValRing (Fin n → D.ramifiedColumns) :=
      Submodule.pi Set.univ (fun _ =>
        (Data.integralColumns.map
            ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
          (p : embValRing)^D.jetCeil p • Data.integralColumns).comap
            (D.ramifiedColumns.subtype.restrictScalars embValRing))
    let F : (Fin n → D.ramifiedColumns) →ₗ[embValRing] D.rows :=
      ∑ i, (((q : ℂ) • D.projectedPoincare (s i)).restrictScalars embValRing).comp
        (LinearMap.proj i)
    ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
      let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
      (K ⊔ F.ker ≤ N.comap F) ∧
      ∀ a b : embValRing,
        let L := K ⊔ F.ker ⊔ b • A
        let T := N ⊔ b • A.map F
        ∃ g : ((Fin n → D.ramifiedColumns) ⧸ L) →ₗ[embValRing] (D.rows ⧸ T),
          (∀ x, g (L.mkQ x) = T.mkQ (F x)) ∧
          g.ker = (T.comap F).map L.mkQ ∧
          g.range = F.range.map T.mkQ ∧
          ((a • A).map L.mkQ).map g = (a • A.map F).map T.mkQ

end R3B051B052Expected
