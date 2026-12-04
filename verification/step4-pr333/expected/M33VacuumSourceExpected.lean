import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33VacuumSourceDefs

/-! Statement-only fixtures for the archived literal vacuum and coset estimates. -/
open Gf NumberField Matrix WeilData Space Subgroup GeneralLinearGroup
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M33VacuumSource

def EvenMultiplier : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (k : ℕ) (b : AutChar E) (g : Gf E n),
    ‖vacuumCoeff (2 * k) b g‖ =
      (((((stdLattice E n).comap g.1.1.mulVecLin).relIndex (stdLattice E n)) : ℝ) ^ k)⁻¹

def InverseIndex : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (g : Gf E n),
    ((stdLattice E n).comap g.1.1.mulVecLin).relIndex (stdLattice E n) =
      ((stdLattice E n).comap (g⁻¹).1.1.mulVecLin).relIndex (stdLattice E n)

def ChosenRepresentative : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (A : Set (FinPlace E)) (γ : Gf E n ⧸ localLevel n A),
    ((cosetRep γ).1 : Gf E n ⧸ localLevel n A) = γ

def LocalCosetInjection : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (A : Set (FinPlace E)),
    Function.Injective (m33LocalCosetTuple (E := E) (n := n) A)

def IdentityIntegral : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (A : Set (FinPlace E)),
    (cosetRep ((1 : Gf E n) : Gf E n ⧸ localLevel n A)).1 ∈ Kf E n

def IdentityReductionLevel : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] {I : Type}
    (chosen : I → FinPlace E) (S : Set (FinPlace E)), Set.range chosen ⊆ S →
    (cosetRep ((1 : Gf E n) : Gf E n ⧸ localLevel n S.conjClosureᶜ)).1 ∈
      levelOf (n := n) chosen ⊥

def IdentityVacuumNorm : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (A : Set (FinPlace E)) (M : ℕ) (b : AutChar E),
    ‖vacuumCoeff M b (cosetRep ((1 : Gf E n) : Gf E n ⧸ localLevel n A)).1‖ = 1

end Step4PR333Expected.M33VacuumSource
