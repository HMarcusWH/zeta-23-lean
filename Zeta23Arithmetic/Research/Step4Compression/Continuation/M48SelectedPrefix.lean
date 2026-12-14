import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47DirectEnough
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ShortWitness

/-! S34P.04 requires one affordable near-spanning family. Construct the
physical family and its ordinary bound before imposing its local index.
The archimedean seesaw, short ramified columns, and ordinary gauge retain
their Alpöge / Claude / Anthropic attribution. -/

noncomputable section
open Finset Module LinearMap Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators Classical

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters}

/-- An admissible choice need only meet the original near-spanning threshold.
The rows may be reselected within the available translates. -/
structure M48SelectedPrefix (D : Data P) where
  q : ℚ
  q_pos : 0 < q
  scale : ∀ l [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l
  t : Finset D.G
  count : (t.card : ℝ) * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1+D.b^2)
  n : ℕ
  y : Fin n → D.rows
  independent : LinearIndependent ℂ y
  near : (1-4/D.b^2) * D.rowDim ≤ n
  member : ∀ i, y i ∈ Set.image2 (fun s φ => m48ScaledMap D q s φ) (t : Set D.G) D.integralRamified
  covolume : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
    exp (n * (D.mainHeight-D.m*D.remainder+D.logB*D.budget))

/-- The selected prefix exists independently of marked-prime index arithmetic.
On this specific choice the covolume even gains a factor of d^(2n). -/
theorem m48_selected_prefix_sharp (D : Data P) :
    ∃ w : M48SelectedPrefix D, ∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
      exp (w.n * (D.mainHeight-D.m*D.remainder+D.logB*D.budget - 2*log P.d)) := by
  classical
  letI : AddCommGroup D.ramifiedColumns := m48RamifiedColumnsAddCommGroup D
  letI : Module.Finite ℂ D.Column := Module.Finite.equiv D.columnCoords.symm
  letI : Module.Finite ℂ D.ramifiedColumns := Module.Finite.range (D.ramifyingOp univ)
  obtain ⟨_,_,t,ht,hr⟩ := D.m47_exact_enough_candidate
  obtain ⟨q,hq,hlog,hv⟩ := D.exists_hybrid_rational_scale
  obtain ⟨S,hS,hspan,hnorm⟩ := D.hybrid_short_norm q hq hlog
  obtain ⟨A⟩ := m48_tagged_basis_exists (m48ScaledMap D q) t S hspan
  have hR (s : D.G) := m48_scaled_range D q hq s
  have ho : span ℂ (Set.range A.y) = ⨆ s ∈ t, (D.projectedPoincare s).range := by
    rw [A.row_span_original]; simp_rw [hR]
  have hdim : A.n = finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) :=
    A.row_dim_original.trans
      (congrArg (fun K : Submodule ℂ D.rows => finrank ℂ ↥K)
        (A.row_span_original.symm.trans ho))
  have sharp (σ : ℂ ≃+* ℂ) : covolumeSq (D.Θ 1 ∘ A.y) σ ≤
      exp (A.n * (D.mainHeight-D.m*D.remainder+D.logB*D.budget - 2*log P.d)) := by
    apply covolumeSq_le
    intro i
    rw [Function.comp_apply, A.row_eq i]
    exact hnorm _ (A.column_mem _) _ σ
  have price := mul_le_mul_of_nonneg_right
    (show (A.used.card : ℝ) ≤ t.card by exact_mod_cast A.used_card_le_original)
    (show 0 ≤ (finrank ℂ D.Column : ℝ) by positivity)
  refine ⟨⟨q,hq,hv,A.used,price.trans ht,A.n,A.y,A.row_independent,?_,?_,?_⟩,sharp⟩
  · simpa only [hdim] using hr
  · intro i
    exact ⟨(A.tag i).1,(A.used_iff _).mpr ⟨i,rfl⟩,A.a (A.tag i).2,
      hS (A.column_mem _),(A.row_eq i).symm⟩
  · intro σ
    exact (sharp σ).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg P.d))) (Nat.cast_nonneg _)))

/-- The strict family may use the full stated budget at its selected rows;
there is no premise about any other translate set or any other family. -/
theorem m48_exact_short_of_selected_index (D : Data P) (w : M48SelectedPrefix D)
    {δ : ℝ} (hfit : δ ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget)
    (hindex : D.IndexLe w.y δ) : ExactShort D :=
  ⟨w.n,w.y,w.independent,w.near,⟨δ,hfit,hindex⟩,w.covolume⟩

/-- The outstanding index condition ranges over one admissible choice for
each arithmetic datum. The same choice supplies the ordinary covolume. -/
def M48SelectedIndexSupply : Prop :=
  ∀ (P : Parameters) (D : Data P), ∃ (w : M48SelectedPrefix D) (δ : ℝ),
    δ ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget ∧ D.IndexLe w.y δ

/-- The selected family needs a measured index only at the level prime and
at served nonsplit primes where the unmarked exponent fails. -/
def m48ExceptionalPlaces (D : Data P) : Finset ℕ :=
  (insert D.N (D.nonsplitPrimes.filter D.IsServed)).filter (fun p => ¬D.isUnmarkedScalePrime p)

/-- Clearing matrices for this selected family at the indicated finite set of primes. -/
def M48ExceptionalMatricesOn (D : Data P) (w : M48SelectedPrefix D) (places : Finset ℕ)
    (price : ℕ → ℝ) : Prop :=
  ∀ p [Fact p.Prime], p ∈ places → ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist),
      p.Coprime ϑ.levelNorm → ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
        exp (-price p) ≤ ‖ιₚ A.det‖ ∧
        ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι

/-- Clearing matrices on the full exceptional set. -/
def M48ExceptionalMatrices (D : Data P) (w : M48SelectedPrefix D) (price : ℕ → ℝ) : Prop :=
  M48ExceptionalMatricesOn D w (m48ExceptionalPlaces D) price

/-- A finite sum of measured logarithmic determinant costs on the exceptional
places suffices. Every other prime is cleared by an identity matrix on this
same family; the marked small-index theorem does not enter. -/
theorem m48_selected_index_of_exceptional_places (D : Data P) (w : M48SelectedPrefix D)
    (price : ℕ → ℝ) (nonneg : ∀ p ∈ m48ExceptionalPlaces D, 0 ≤ price p) {δ : ℝ}
    (total : ∑ p ∈ m48ExceptionalPlaces D, price p ≤ δ)
    (hard : M48ExceptionalMatrices D w price) : D.IndexLe w.y δ := by
  classical
  refine ⟨fun p => if p ∈ m48ExceptionalPlaces D then price p else 0, ?_, ?_⟩
  · intro U
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp _ => nonneg p hp)).trans total
  · intro p _ ι ϑ hQ
    by_cases hm : p ∈ m48ExceptionalPlaces D
    · simpa only [if_pos hm] using hard p hm ι ϑ hQ
    · have hunit : ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing, A.det = 1 ∧
          ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι := by
        by_cases hu : D.isUnmarkedScalePrime p
        · exact D.zero_index_of_unmarked_scale ι (D.isSmallNonsplit_of_mem_scale hu.1)
            (by simpa only [Data.hybridScaleExponent, if_pos hu] using w.scale p) ϑ hQ w.t w.y w.member
        · have hN : p ≠ D.N := fun e => hm (Finset.mem_filter.mpr
              ⟨Finset.mem_insert.mpr (Or.inl e),hu⟩)
          have hout : p ∉ D.nonsplitPrimes := by
            intro hp
            by_cases served : D.IsServed p
            · exact hm (Finset.mem_filter.mpr
                ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,served⟩)),hu⟩)
            · exact hu (D.isUnmarkedScalePrime_of_not_served hp served)
          have hd : p ≠ P.d := fun e => hout (e.symm ▸ D.ramified_mem_nonsplit_scale)
          have hq : ‖(w.q : ℂ_[p])‖ = 1 := by
            have he : D.hybridScaleExponent p = 0 := by
              simp only [Data.hybridScaleExponent, if_neg hu, Data.retainedScaleExponent,
                Data.allowedLoss, if_neg hout, if_neg hN, sub_zero, Int.floor_zero]
            simpa only [he,zpow_zero] using w.scale p
          apply D.unit_index_of_integral_family ι ϑ w.y
          intro i
          obtain ⟨s,_,φ,hφ,he⟩ := w.member i
          rw [← he]
          exact D.projected_integral_of_unit_scale ι hN hd hq ϑ hQ s hφ
      obtain ⟨A,hdet,hrow⟩ := hunit
      exact ⟨A, by simp [hm,hdet], hrow⟩

/-- To finish the exact short deduction it suffices to measure the selected
matrix determinants on the finite exceptional set within the original cap. -/
theorem m48_exact_short_of_exceptional_places (D : Data P) (w : M48SelectedPrefix D)
    (price : ℕ → ℝ) (nonneg : ∀ p ∈ m48ExceptionalPlaces D, 0 ≤ price p)
    (total : ∑ p ∈ m48ExceptionalPlaces D, price p ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget)
    (hard : M48ExceptionalMatrices D w price) : ExactShort D :=
  m48_exact_short_of_selected_index D w le_rfl
    (m48_selected_index_of_exceptional_places D w price nonneg total hard)

/-- The level is paid by the Fourier preimage. Only served nonsplit primes
with a failing unmarked exponent require additional clearing matrices. -/
theorem m48_exact_short_of_served_places (D : Data P) (w : M48SelectedPrefix D)
    (price : ℕ → ℝ) (nonneg : ∀ p ∈ (m48ExceptionalPlaces D).erase D.N, 0 ≤ price p)
    (total : w.t.card * finrank ℂ D.Column * (D.allowedLoss D.N * log D.N) +
      ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, price p ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget)
    (hard : M48ExceptionalMatricesOn D w ((m48ExceptionalPlaces D).erase D.N) price) : ExactShort D := by
  classical
  let L : ℝ := w.t.card * finrank ℂ D.Column * (D.allowedLoss D.N * log D.N)
  have he : D.N ∈ m48ExceptionalPlaces D := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self .., fun h => D.m48_level_not_nonsplit h.1⟩
  have hloss : 0 ≤ D.allowedLoss D.N := by
    rw [Data.allowedLoss, ite_eq_right D.m48_level_not_nonsplit, ite_eq_left rfl]
    have hf : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
    linarith
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg hloss (Real.log_natCast_nonneg D.N))
  apply m48_exact_short_of_exceptional_places D w (fun p => if p = D.N then L else price p)
  · intro p hp
    by_cases h : p = D.N
    · simpa only [ite_eq_left h] using hL
    · simpa only [ite_eq_right h] using nonneg p (Finset.mem_erase.mpr ⟨h,hp⟩)
  · rw [← Finset.sum_erase_add _ _ he, ite_eq_left rfl]
    have hsum : (∑ p ∈ (m48ExceptionalPlaces D).erase D.N, if p = D.N then L else price p) =
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, price p :=
      Finset.sum_congr rfl fun _ hp => ite_eq_right (Finset.mem_erase.mp hp).1
    rw [hsum, add_comm]
    exact total
  · intro p _ hp ι ϑ hQ
    by_cases h : p = D.N
    · subst p
      simpa [L] using D.m48_level_projected_index ι (w.scale D.N) ϑ hQ w.t w.y w.member
    · simpa only [ite_eq_right h] using hard p (Finset.mem_erase.mpr ⟨h,hp⟩) ι ϑ hQ

end Zeta23Arithmetic.Research.Step4Compression.Continuation
