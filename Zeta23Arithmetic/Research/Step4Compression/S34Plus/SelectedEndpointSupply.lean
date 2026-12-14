import Zeta23Arithmetic.Research.Step4Compression.S34Plus.MarkedEndpointPrice
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.OriginalTargetPrefix
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedDiagonalPrice

/-!
R3-03 follow-up: consume the actual non-diagonal marked-source certificate
on one original short family of exactly the original target rank.

The new arithmetic estimate is in MarkedEndpointPrice: the literal repeated
marked-fiber cost at jetCeil is at most (129/logB)*loss*dim(Column). This
module fixes its real price before all places and twists, combines only the
exceptional non-level primes, pays the existing level Fourier charge once,
and uses the original all-place identity receiver everywhere else.

The construction retains the actual B051/B052 type and physical-transfer
inputs, Alpöge / Claude / Anthropic attribution and upstream
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
It does not invoke the excluded final marked-index or product-type endpoint.
Full type/value/structural/instance exclusion is still unqualified.

Literal receiver expectations were frozen at
b63f79969850e710e643470197e622c661fe8b88 before these proof bodies.
All declarations in this module are candidates, not qualification receipts.
-/

noncomputable section
open Finset Module LinearMap Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators Classical

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters}

/-- Source-derived real charge, independent of the place and the chosen mark. -/
def selectedEndpointPrimePrice (D : Data P) (w : M48SelectedPrefix D) (p : ℕ) : ℝ :=
  (129 / D.logB) * D.loss p * finrank ℂ D.Column * (w.t.card : ℝ) * log (p : ℝ)

/-- The literal level price plus the affordable non-diagonal endpoint charges. -/
def selectedEndpointPrice (D : Data P) (w : M48SelectedPrefix D) : ℝ :=
  selectedDiagonalLevelPrice D w +
    ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, selectedEndpointPrimePrice D w p

private theorem endpoint_mem (D : Data P) {p : ℕ}
    (hp : p ∈ (m48ExceptionalPlaces D).erase D.N) :
    p ∈ D.nonsplitPrimes ∧ D.IsServed p ∧ ¬D.isUnmarkedScalePrime p := by
  obtain ⟨hne, hE⟩ := Finset.mem_erase.mp hp
  rw [m48ExceptionalPlaces] at hE
  obtain ⟨hi, hu⟩ := Finset.mem_filter.mp hE
  have hs := (Finset.mem_insert.mp hi).resolve_left hne
  obtain ⟨hn, hserved⟩ := Finset.mem_filter.mp hs
  exact ⟨hn, hserved, hu⟩

private theorem endpoint_level_mem (D : Data P) : D.N ∈ m48ExceptionalPlaces D :=
  Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,
    fun h => D.m48_level_not_nonsplit h.1⟩

private theorem endpoint_loss_nonneg (D : Data P) (p : ℕ) : 0 ≤ D.loss p := by
  unfold Data.loss
  positivity

private theorem endpoint_log_pos (D : Data P) : 0 < D.logB := by
  have h : (64 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  linarith

private theorem endpoint_prime_nonneg (D : Data P) (w : M48SelectedPrefix D)
    (p : ℕ) : 0 ≤ selectedEndpointPrimePrice D w p := by
  unfold selectedEndpointPrimePrice
  exact mul_nonneg
    (mul_nonneg (mul_nonneg
      (mul_nonneg (div_nonneg (by norm_num) (endpoint_log_pos D).le)
        (endpoint_loss_nonneg D p)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (Real.log_natCast_nonneg p)

private theorem endpoint_prime_le_allowance (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} (hp : p ∈ (m48ExceptionalPlaces D).erase D.N) :
    selectedEndpointPrimePrice D w p ≤
      ((w.t.card : ℝ) * finrank ℂ D.Column) * (D.allowedLoss p * log (p : ℝ)) := by
  have hL : (64 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hcoef : (129 : ℝ) / D.logB ≤ 3 :=
    (div_le_iff₀ (endpoint_log_pos D)).mpr (by linarith)
  have hloss : (129 / D.logB) * D.loss p ≤ D.allowedLoss p := by
    rw [Data.allowedLoss, if_pos (endpoint_mem D hp).1]
    exact mul_le_mul_of_nonneg_right hcoef (endpoint_loss_nonneg D p)
  calc
    selectedEndpointPrimePrice D w p = ((129 / D.logB) * D.loss p) *
        ((finrank ℂ D.Column : ℝ) * (w.t.card : ℝ) * log (p : ℝ)) := by
      unfold selectedEndpointPrimePrice
      ring
    _ ≤ D.allowedLoss p *
        ((finrank ℂ D.Column : ℝ) * (w.t.card : ℝ) * log (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hloss (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg p))
    _ = _ := by ring

private theorem endpoint_price_le_cap (D : Data P) (w : M48SelectedPrefix D) :
    selectedEndpointPrice D w ≤ 5*D.rowDim*log (1+D.b^2)*D.budget := by
  let T : ℝ := (w.t.card : ℝ) * finrank ℂ D.Column
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum : (∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
      selectedEndpointPrimePrice D w p) ≤
      T * ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, D.allowedLoss p * log (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => endpoint_prime_le_allowance D w hp)
  calc
    selectedEndpointPrice D w =
        T * (D.allowedLoss D.N * log D.N) +
          ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, selectedEndpointPrimePrice D w p := rfl
    _ ≤ T * (D.allowedLoss D.N * log D.N) +
        T * ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, D.allowedLoss p * log (p : ℝ) :=
      add_le_add_left hsum _
    _ = T * ∑ p ∈ m48ExceptionalPlaces D, D.allowedLoss p * log (p : ℝ) := by
      rw [← Finset.sum_erase_add _ _ (endpoint_level_mem D)]
      ring
    _ ≤ T * D.budget := mul_le_mul_of_nonneg_left
      (D.sum_allowedLoss_mul_log_le (m48ExceptionalPlaces D)) hT
    _ ≤ 5*D.rowDim*log (1+D.b^2)*D.budget :=
      mul_le_mul_of_nonneg_right w.count (Data.HasLogBound.pos D).le

private theorem endpoint_nonlevel_matrices (D : Data P) (w : M48SelectedPrefix D) :
    M48ExceptionalMatricesOn D w ((m48ExceptionalPlaces D).erase D.N)
      (selectedEndpointPrimePrice D w) := by
  intro p _ hp ι ϑ hQ
  obtain ⟨hn, hs, hu⟩ := endpoint_mem D hp
  have hsmall : (p : ℝ) < D.x₁ :=
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  obtain ⟨Λ, hΛ⟩ := D.exists_isMarked hsmall hs
  have vq : ‖(w.q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p := by
    simpa only [Data.hybridScaleExponent, if_neg hu] using w.scale p
  obtain ⟨l, _hl, B, _hdet, hnorm, hrows⟩ :=
    D.m48_marked_endpoint_local_matrix ι hn hΛ vq w.t w.y w.member
  exact ⟨B, hnorm, fun i => hrows ϑ hQ i⟩

private theorem endpoint_index (D : Data P) (w : M48SelectedPrefix D) :
    D.IndexLe w.y (selectedEndpointPrice D w) := by
  let L : ℝ := selectedDiagonalLevelPrice D w
  apply m48_selected_index_of_exceptional_places D w
    (fun p => if p = D.N then L else selectedEndpointPrimePrice D w p)
  · intro p hp
    by_cases h : p = D.N
    · simpa only [if_pos h] using selected_diagonal_level_price_nonneg D w
    · simpa only [if_neg h] using endpoint_prime_nonneg D w p
  · unfold selectedEndpointPrice
    rw [← Finset.sum_erase_add _ _ (endpoint_level_mem D), if_pos rfl]
    have hsum : (∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
        if p = D.N then L else selectedEndpointPrimePrice D w p) =
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, selectedEndpointPrimePrice D w p :=
      Finset.sum_congr rfl fun p hp => if_neg (Finset.mem_erase.mp hp).1
    rw [hsum, add_comm]
  · intro p _ hp ι ϑ hQ
    by_cases h : p = D.N
    · subst p
      simpa only [if_pos rfl, L, selectedDiagonalLevelPrice] using
        D.m48_level_projected_index ι (w.scale D.N) ϑ hQ w.t w.y w.member
    · simpa only [if_neg h] using
        endpoint_nonlevel_matrices D w p (Finset.mem_erase.mpr ⟨h, hp⟩) ι ϑ hQ

/-- One actual original short family of the exact target rank, with the
literal affordable index and sharp all-embedding covolume on those rows. -/
theorem selected_endpoint_target {P : Parameters} (D : Data P) :
    ∃ (w : M48SelectedPrefix D) (δ : ℝ),
      w.n = Nat.ceil ((1-4/D.b^2)*D.rowDim) ∧
      δ = (w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
          (D.allowedLoss D.N * log D.N) +
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
          (129 / D.logB) * D.loss p * finrank ℂ D.Column *
            (w.t.card : ℝ) * log (p : ℝ) ∧
      δ ≤ 5*D.rowDim*log (1+D.b^2)*D.budget ∧
      D.IndexLe w.y δ ∧
      ∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
        exp (w.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)) := by
  obtain ⟨m, a, w, _hm, _hshort, _hspan, _hindependent, hn, _htags, _hnorm, hsharp⟩ :=
    original_target_prefix_exists D
  exact ⟨w, selectedEndpointPrice D w, hn, rfl,
    endpoint_price_le_cap D w, endpoint_index D w, hsharp⟩

/-- Literal selected-index supplier. The arithmetic premise is supplied by
the new raw marked endpoint bound, retaining its B051/B052 dependencies. -/
theorem selected_endpoint_index_supply : M48SelectedIndexSupply := by
  intro P D
  obtain ⟨w, δ, _hn, _hprice, hcap, hindex, _hsharp⟩ := selected_endpoint_target D
  exact ⟨w, δ, hcap, hindex⟩

/-- The original exact-short statement, with no added delta sign or positive
dimension premise. Qualification of the source and retained inputs remains open. -/
theorem selected_endpoint_exact_short {P : Parameters} (D : Data P) : ExactShort D := by
  obtain ⟨w, δ, _hn, _hprice, hcap, hindex, _hsharp⟩ := selected_endpoint_target D
  exact m48_exact_short_of_selected_index D w hcap hindex

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
