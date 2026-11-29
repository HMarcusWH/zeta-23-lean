/-! Deliberately invalid audit fixtures, isolated from the terminal proof.
Production audits reject this module's origin. Never import it in a proof root.
-/
namespace New
theorem grh : True := True.intro
end New

-- Isolated mock target for the semantic-alias control. This Init-only fixture
-- must never be imported with Mathlib or by a production proof/audit root.
def RiemannHypothesis : Prop := ∀ n : Nat, n = n

-- Isolated mock of Mathlib's numeral class, used only by the source-origin
-- policy controls. These declarations must never enter a production stage's
-- proof imports or be presented as a qualified source-bridge audit.
class Nat.AtLeastTwo (n : Nat) : Prop where
  prop : 2 ≤ n

namespace Zeta23.RHReference
theorem originalGz_eq_literalG._proof_fixture_two : Nat.AtLeastTwo 2 :=
  ⟨Nat.le_refl 2⟩
theorem principal_literal_windows._proof_fixture_three : Nat.AtLeastTwo 3 :=
  ⟨Nat.le.step (Nat.le_refl 2)⟩
theorem originalGz_eq_literalG._proof_fixture_four : Nat.AtLeastTwo 4 :=
  ⟨Nat.le.step (Nat.le.step (Nat.le_refl 2))⟩
theorem originalGz_eq_literalG._proof_fixture_nonNumeral : True := True.intro
theorem unrelated_source_helper._proof_fixture_two : Nat.AtLeastTwo 2 :=
  ⟨Nat.le_refl 2⟩
end Zeta23.RHReference

namespace DirectWindowFixtures
abbrev AliasTarget := RiemannHypothesis
theorem aliasEndpoint : AliasTarget := fun _ => rfl
theorem hiddenRH : AliasTarget ∧ True := ⟨aliasEndpoint, True.intro⟩
axiom forbidden : True
theorem extraAxiom : True := forbidden
theorem admitted : True := by sorry
def hidden : True := New.grh
theorem hiddenEndpoint : True := hidden
theorem typeOnly (_h : New.grh = True.intro) : True := True.intro
inductive Branch where
  | good
  | bad (_h : New.grh = True.intro)
def structuralEndpoint : Branch := Branch.good
theorem good : True := True.intro
end DirectWindowFixtures
