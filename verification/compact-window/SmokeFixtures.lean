/-! Deliberately invalid, Init-only audit fixtures. Production proofs never
import this module; production origin checks reject it. -/
namespace New
theorem grh : True := True.intro
end New

def RiemannHypothesis : Prop := ∀ n : Nat, n = n

namespace CompactWindowFixtures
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
end CompactWindowFixtures
