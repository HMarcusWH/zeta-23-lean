import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix

/-!
Retrospective literal schema audit of the unchanged baseline selected carrier.
These are projection types, not new arithmetic theorems or supplier evidence.
Using the nominal carrier is unavoidable here; the field laws themselves are
expanded literally so removing or weakening a field cannot be hidden behind
the terminal's reference to the same nominal carrier.
-/
noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R2S34PlusExpected

def CarrierQ := ∀ {P : Parameters} {D : Data P} (_w : M48SelectedPrefix D), ℚ
def CarrierQPos : Prop :=
  ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D), 0 < w.q
def CarrierScale : Prop :=
  ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D) (p : ℕ) [Fact p.Prime],
    ‖(w.q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p
def CarrierT := ∀ {P : Parameters} {D : Data P} (_w : M48SelectedPrefix D), Finset D.G
def CarrierCount : Prop :=
  ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D),
    (w.t.card : ℝ) * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1+D.b^2)
def CarrierN := ∀ {P : Parameters} {D : Data P} (_w : M48SelectedPrefix D), ℕ
def CarrierY := ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D), Fin w.n → D.rows
def CarrierIndependent : Prop :=
  ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D), LinearIndependent ℂ w.y
def CarrierNear : Prop :=
  ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D),
    (1-4/D.b^2) * D.rowDim ≤ w.n
def CarrierMember : Prop :=
  ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D) (i : Fin w.n),
    w.y i ∈ Set.image2 (fun s φ => m48ScaledMap D w.q s φ)
      (w.t : Set D.G) D.integralRamified
def CarrierCovolume : Prop :=
  ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D) (σ : ℂ ≃+* ℂ),
    covolumeSq (D.Θ 1 ∘ w.y) σ ≤
      exp (w.n * (D.mainHeight-D.m*D.remainder+D.logB*D.budget))

def SelectedSupply : Prop :=
  ∀ (P : Parameters) (D : Data P), ∃ (w : M48SelectedPrefix D) (δ : ℝ),
    δ ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget ∧ D.IndexLe w.y δ

def ExceptionalMatrices {P : Parameters} (D : Data P) (w : M48SelectedPrefix D)
    (places : Finset ℕ) (price : ℕ → ℝ) : Prop :=
  ∀ p [Fact p.Prime], p ∈ places → ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist),
    p.Coprime ϑ.levelNorm → ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
      exp (-price p) ≤ ‖ιₚ A.det‖ ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι

def WrongScaleOnlyLevel : Prop :=
  ∀ {P : Parameters} {D : Data P} (w : M48SelectedPrefix D) (p : ℕ) [Fact p.Prime],
    p = D.N → ‖(w.q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p

def WrongFamilyAfterLocal : Prop :=
  ∀ (P : Parameters) (D : Data P) (p : ℕ) [Fact p.Prime]
    (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
    ∃ (w : M48SelectedPrefix D) (δ : ℝ),
      δ ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget ∧ D.IndexLe w.y δ

def WrongAddedDeltaSign : Prop :=
  ∀ (P : Parameters) (D : Data P), ∃ (w : M48SelectedPrefix D) (δ : ℝ),
    0 ≤ δ ∧ δ ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget ∧ D.IndexLe w.y δ

end R2S34PlusExpected
