import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34GlobalWord
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33ActualArrow
import Zeta23Arithmetic.Lib.ClassField.HeckeL.EulerProduct

/-! M34 literal arithmetic tail: the retained finite-place inverse-square
bound removes the last additional counting premise. The proof uses the
source theorem sum_inv_minFac_sq_le_finrank, attributed to Alpöge / Claude /
Anthropic, Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
No claim of elaboration or independent supplier qualification. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open NumberField Module Fintype Matrix Gf WeilData
open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

attribute [local instance] m34ResidueFintype

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

lemma m34_local_letter_price (w : FinPlace E) (r : ℕ) (hr : Fintype.card n=r) (hr6 : 6≤r) :
    (∑ a : M34LocalLetter (n:=n) w,m34GlobalWeight r ⟨w,a⟩) ≤
      ((2:ℝ)^(r/2-3))⁻¹*((w.q.minFac:ℝ)^2)⁻¹ := by
  have hcardN : Nat.card (ResField w) = w.q := card_ResField w
  have hcard : Fintype.card (ResField w)=w.q := by
    simpa [Nat.card_eq_fintype_card] using hcardN
  simp only [m34GlobalWeight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    m34_local_letter_card,hcard,hr,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hqp : 0<w.q := (show 0<1 by decide).trans w.one_lt_q
  exact m34_letter_scalar (w.q:ℝ) (w.q.minFac:ℝ) r (by exact_mod_cast (show 2≤w.q by have hw := w.one_lt_q; omega))
    (by exact_mod_cast Nat.minFac_pos w.q)
    (by exact_mod_cast Nat.le_of_dvd hqp (Nat.minFac_dvd w.q)) hr6

/-- Count a finite subset of the infinite alphabet by its finite place
projection and the full vector alphabets above those places. No exchange
of infinite sums. The only prime-counting theorem is the retained
sum_inv_minFac_sq_le_finrank on the actual E. -/
theorem m34_letter_budget (r : ℕ) (hr : Fintype.card n=r) (hr0 : 10000≤r)
    (hdeg : finrank ℚ E ≤ r^3) (S : Finset (M34GlobalLetter (E:=E) (n:=n))) :
    (∑ a ∈ S,m34GlobalWeight r a) ≤ 1/(400*(r:ℝ)) := by
  classical
  let T : Finset (FinPlace E) := S.image Sigma.fst
  let B (w : FinPlace E) : Finset (M34GlobalLetter (E:=E) (n:=n)) :=
    Finset.univ.image (Sigma.mk w)
  have hsub : S⊆T.biUnion B := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨a.1,Finset.mem_image_of_mem _ ha,
      Finset.mem_image.mpr ⟨a.2,Finset.mem_univ _,rfl⟩⟩
  have hd : Set.PairwiseDisjoint (↑T : Set (FinPlace E)) B := by
    intro w hw v hv hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hb
    exact hne (congrArg Sigma.fst (hx.trans hy.symm))
  have hB (w : FinPlace E) :
      (∑ a ∈ B w,m34GlobalWeight r a) = ∑ a : M34LocalLetter (n:=n) w,m34GlobalWeight r ⟨w,a⟩ := by
    dsimp [B]
    rw [Finset.sum_image]
    intro a _ b _ hab
    simpa using hab
  have hpow : (1600:ℝ)*(r:ℝ)^4 ≤ (2:ℝ)^(r/2-1) := by
    exact_mod_cast m33_large_rank_power r hr0
  have he : r/2-1=(r/2-3)+2 := by omega
  have hpow' : (400:ℝ)*(r:ℝ)^4 ≤ (2:ℝ)^(r/2-3) := by
    rw [he,pow_add] at hpow
    norm_num at hpow
    linarith only [hpow]
  have hrp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hdeg' : (finrank ℚ E:ℝ) ≤ (r:ℝ)^3 := by exact_mod_cast hdeg
  calc
    _ ≤ ∑ a ∈ T.biUnion B,m34GlobalWeight r a := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => by unfold m34GlobalWeight; positivity)
    _ = ∑ w ∈ T,∑ a : M34LocalLetter (n:=n) w,m34GlobalWeight r ⟨w,a⟩ := by
      rw [Finset.sum_biUnion hd]
      simp_rw [hB]
    _ ≤ ∑ w ∈ T,((2:ℝ)^(r/2-3))⁻¹*((w.q.minFac:ℝ)^2)⁻¹ :=
      Finset.sum_le_sum (fun w _ => m34_local_letter_price w r hr (by omega))
    _ = ((2:ℝ)^(r/2-3))⁻¹ * ∑ w ∈ T,((w.q.minFac:ℝ)^2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ ((2:ℝ)^(r/2-3))⁻¹*(finrank ℚ E:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_inv_minFac_sq_le_finrank T) (by positivity)
    _ ≤ ((2:ℝ)^(r/2-3))⁻¹*(r:ℝ)^3 :=
      mul_le_mul_of_nonneg_left hdeg' (by positivity)
    _ ≤ ((400:ℝ)*(r:ℝ)^4)⁻¹*(r:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpow') (by positivity)
    _ = 1/(400*(r:ℝ)) := by field_simp [hrp.ne'] <;> ring

/-- Uniform absolute Rallis tail on the actual finite adelic quotient,
using only actual rank, degree and chain size. New candidate, not an axiom. -/
theorem m34_vacuum_hasSum (r m : ℕ) (hr : Fintype.card n=r) (hr0 : 10000≤r)
    (hm : 1 ≤ m) (hmr : m≤r) (hdeg : finrank ℚ E≤r^3)
    (b : AutChar E) (A : Set (FinPlace E)) :
    ∃ δ : ℝ, 0≤δ ∧ δ≤1/(200*(m:ℝ)) ∧ HasSum (fun γ : Gf E n ⧸ localLevel n A =>
      if γ=((1:Gf E n):Gf E n ⧸ localLevel n A) then 0 else ‖vacuumCoeff (6*r) b (cosetRep γ).1‖) δ := by
  let s : ℝ := 1/(400*(r:ℝ))
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hr1 : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmr' : (m:ℝ)≤r := by exact_mod_cast hmr
  obtain ⟨hlt,hprice⟩ := m33_geometric_price (r:ℝ) (m:ℝ) s hr1 hm1 hmr' hs (by rfl)
  obtain ⟨δ,hδ,hδs,hδsum⟩ := m34_vacuum_hasSum_of_letter_budget r b A s hs hlt
    (fun T => m34_letter_budget r hr hr0 hdeg T)
  exact ⟨δ,hδ,hδs.trans hprice,hδsum⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation

open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

/-- Discharge the precise new absolute-tail premise of M33ActualChain.
The retained arithmetic formula and all source dependencies are still
charged; no proof promotion or local compiler pass is asserted. -/
lemma m34_actual_arrow_tail (i : ℕ) :
    ∃ δ : ℝ, 0≤δ ∧ δ≤1/(200*(D.m:ℝ)) ∧ HasSum (fun γ : D.m33ArrowCoset =>
      if γ=D.m33ArrowIdentity then 0 else ‖D.m33ArrowVacuum i γ‖) δ := by
  obtain ⟨hr,hm,hmr,hdeg⟩ := D.m33_degree_rank_budget
  obtain ⟨h0,h1⟩ := D.m33_first_arrow_ranks
  simpa [Data.m33ArrowCoset,Data.m33ArrowIdentity,Data.m33ArrowVacuum,h1] using
    m34_vacuum_hasSum (E:=D.E) (n:=D.GridIndex false 0 0) D.r D.m h0 hr hm hmr hdeg
      (D.gridChar (1:D.MFoldTwist) true i (D.GridIndex false 0 1))
      (D.triangleModulus false (1:D.MFoldTwist)).places.conjClosureᶜ

end Data
