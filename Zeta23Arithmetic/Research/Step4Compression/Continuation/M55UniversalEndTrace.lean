import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55TraceDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55EndPeriodSet

/-! M55 new universal intersection of actual stage invariants. Candidate only.
Source state types follow GridMove.endKernel, GridMove.endDatum and
GridFirstColumns.endPeriod_mem at the exact pinned revision.
The extracted list retains a witness of a phase-weighted terminal pairing;
it is not an arbitrary decomposition into values in a ball. -/
noncomputable section
open Finset Fintype Function Matrix Space Pointwise
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P) (ϑ : D.MFoldTwist)

theorem m55_reach_invariant (y : ∀ _, _) :
    D.M55Invariant ϑ y (D.M55Reach ϑ y) := by
  constructor
  · intro z g S hS
    exact hS.1 z g
  · intro x z j hj g h v hv S hS
    exact hS.2 x z j hj g h v (hv S hS)

theorem m55_terminal_phase (y : ∀ _, _) (w a : ℂ) (hw : M55Phase w)
    (ha : a ∈ D.M55TerminalSet ϑ y) : w*a ∈ D.M55TerminalSet ϑ y := by
  obtain ⟨g,v',v,c,hv',hv,hc,heq⟩ := ha
  exact ⟨g,v',v,w*c,hv',hv,m55_phase_mul w c hw hc,by rw [heq]; ring⟩

theorem m55_actual_labelled_trace {n : ℕ} {Λ : GridDatum ϑ}
    (hΛ : IsTidy n (D.path D.m) Λ) {y} (hy : FixedByEndLevels ϑ y) :
    D.M55LabelledTrace ϑ (n := n) Λ y := by
  obtain ⟨X,W,c,s,hW,hc,e⟩ := hΛ.isShortSum
  let A : Set ℂ := {b | ∃ x ∈ W, ∃ g v' v, D.M55Reach ϑ y false D.m g v' ∧
    D.M55Reach ϑ y true D.m (endBlockPoint ϑ g) v ∧ b = c x * D.endPairing v' v}
  have hI := D.m55_reach_invariant ϑ y
  have hm := m55_endPeriod_mem_labelled hΛ hy (D.M55Reach ϑ y) A X W c s e hI.2 hI.1
    (fun x hx {g v' v} hv' hv => ⟨x,hx,g,v',v,hv',hv,rfl⟩)
  obtain ⟨a,ha,heq⟩ := m55_unpack_sum _ _ _ hm
  exact ⟨X,W,c,s,hW,hc,e,a,ha,heq⟩

/-- The same labelled list projects to the phase-weighted universal trace. -/
theorem m55_trace_of_labelled {n : ℕ} {Λ : GridDatum ϑ} {y}
    (ht : D.M55LabelledTrace ϑ (n := n) Λ y) : D.M55ActualTrace ϑ (n := n) Λ y := by
  obtain ⟨X,W,c,s,hW,hc,e,a,ha,heq⟩ := ht
  refine ⟨W.card,hW,a,?_,heq⟩
  intro i
  obtain ⟨x,hx,g,v',v,hv',hv,hval⟩ := ha i
  have hp : M55Phase (c x) := by
    by_cases hz : c x = 0
    · exact Or.inl hz
    · exact Or.inr (hc x hz).1
  exact ⟨g,v',v,c x,hv',hv,hp,hval⟩

/-- Universal trace on one actual grid datum and one actual input pair. -/
theorem m55_actual_trace {n : ℕ} {Λ : GridDatum ϑ}
    (hΛ : IsTidy n (D.path D.m) Λ) {y} (hy : FixedByEndLevels ϑ y) :
    D.M55ActualTrace ϑ (n := n) Λ y :=
  D.m55_trace_of_labelled ϑ (D.m55_actual_labelled_trace ϑ hΛ hy)

/-- Uniform test of a member of the terminal set. No restriction on the
number of fields or on the cardinality of a test family. -/
theorem m55_terminal_test {F : Type*} [NormedField F] (y : ∀ _, _)
    (S : D.M55StagePredicate) (hS : D.M55Invariant ϑ y S)
    (σ : ℂ →+* F) (M : ℂ) (R : ℝ)
    (hA : ∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint ϑ g) v →
      ‖σ (M * D.endPairing v' v)‖ ≤ R)
    (a : ℂ) (ha : a ∈ D.M55TerminalSet ϑ y) : ‖σ (M*a)‖ ≤ R := by
  obtain ⟨g,v',v,w,hv',hv,hw,heq⟩ := ha
  rw [heq]
  exact m55_scaled_phase_bound σ M w _ R hw (hA (hv' S hS) (hv S hS))

/-- One actual trace, every paid test; local tests retain the unit ball,
ordinary tests pay the actual finite count. -/
theorem m55_actual_trace_all_tests {n : ℕ} {Λ : GridDatum ϑ} {y}
    (ht : D.M55ActualTrace ϑ (n := n) Λ y) :
    ∃ N ≤ tupleBound ϑ ^ n, ∃ a : Fin (D.M55TermCount ϑ N) → ℂ,
      (∀ j, a j ∈ D.M55TerminalSet ϑ y) ∧ (endPeriod Λ y = ∑ j, a j) ∧
      ∀ (F : Type) [NormedField F] (S : D.M55StagePredicate)
      (hS : D.M55Invariant ϑ y S) (σ : ℂ →+* F) (M : ℂ) (R : ℝ),
      0 ≤ R → (∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint ϑ g) v →
        ‖σ (M*D.endPairing v' v)‖ ≤ R) →
      (∀ j, ‖σ (M*a j)‖ ≤ R) ∧
      ‖σ (M*endPeriod Λ y)‖ ≤ (D.M55TermCount ϑ N : ℝ)*R ∧
      ((∀ x z : F, ‖x+z‖ ≤ max ‖x‖ ‖z‖) → ‖σ (M*endPeriod Λ y)‖ ≤ R) := by
  obtain ⟨N,hN,a,ha,heq⟩ := ht
  refine ⟨N,hN,a,ha,heq,?_⟩
  intro F _ S hS σ M R hR hA
  have hj : ∀ j, ‖σ (M*a j)‖ ≤ R := fun j =>
    D.m55_terminal_test ϑ y S hS σ M R hA _ (ha j)
  refine ⟨hj,?_,?_⟩
  · rw [heq]
    simpa using m55_finite_arch_bound σ M a R hj
  · intro hm
    rw [heq]
    exact m55_finite_local_bound σ M a R hm hR hj

end Data
