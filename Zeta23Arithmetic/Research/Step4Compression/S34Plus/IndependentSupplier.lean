import Zeta23Arithmetic.Research.Step4Compression.S34Plus.ExactReceivers
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PeriodTraceWitness
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightReceipts
import Zeta23Arithmetic.Research.Step4Compression.S3.LongFormsOfRowPos
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.Targets

/-! Complete the caller's independent prefix using the trace period. The
forward determinant bound and the reciprocal bound use the same fitted
twists. The arithmetic of the grid, periods and reciprocal volumes retains
its Alpöge / Claude / Anthropic attribution. -/
noncomputable section
open Filter Real Module Submodule Parameters LevelPlaces.LevelForm
namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Eighth-price completion of an arbitrary near-spanning prefix. The empty
row space uses only the original covolume and index inequalities. -/
theorem long_forms_five_halves_via_trace {P : Parameters} (D : Data P)
    {n : ℕ} (y : Fin n → D.rows) (δ V : ℝ) (hi : LinearIndependent ℂ y)
    (hnear : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (hI : D.IndexLe y δ)
    (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    D.rowDim * (D.mainHeight - (5 / 2 : ℝ) * (D.logB * D.budget)) ≤ V + 2 * δ := by
  classical
  by_cases hd : D.rowDim = 0
  · have hn : n ≤ D.rowDim := by simpa using hi.fintype_card_le_finrank
    have hn0 : n = 0 := by omega
    subst n
    have hV : 0 ≤ V := Real.one_le_exp_iff.mp (by
      simpa [covolumeSq, Matrix.det_isEmpty] using hy (RingEquiv.refl ℂ))
    obtain ⟨e, he, _⟩ := hI
    have hδ : 0 ≤ δ := by simpa using he (∅ : Finset ℕ)
    simp only [hd, Nat.cast_zero, zero_mul]
    linarith
  obtain ⟨c, hc, hspan⟩ := trace_common_period D
  obtain ⟨w, _⟩ := fixedCompletion_of_relative_span D y V δ hi hI hy c hc (hspan y)
  let cost := m49Q D w.k + (w.k : ℝ) * m49G D
  have forward : HeightLe (V + 2 * δ + cost) (fun ι => D.𝔷 (w.θ ι) / D.𝔷 1) := by
    dsimp only [cost]
    convert m49_forward_height w using 1 <;> ring
  have paired := S4.defect_priced_height_cancel D.rowDim D.mainHeight (D.logB * D.budget)
    V δ cost (fun ι => D.𝔷 (w.θ ι)) (D.𝔷 (1 : D.MFoldTwist))
    (m49_vol_nonzero w).1 (m49_vol_nonzero w).2
    (Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit (Nat.pos_of_ne_zero hd)) forward
  have hdim : (D.rowDim : ℝ) = n + w.k := by exact_mod_cast w.dim_eq
  have hk : (w.k : ℝ) ≤ 4 / D.b ^ 2 * D.rowDim := by nlinarith only [hdim, hnear]
  have hb : 0 < D.b := Data.HasLogBound.pos D
  have hL : D.b ≤ D.logB * D.budget := D.le_of_hasLogBound
  have hcost : cost ≤ D.rowDim * (D.logB * D.budget) / 2 := calc
    cost ≤ (w.k : ℝ) * (D.b ^ 3 / 8) := m49_price_eighth w
    _ ≤ (4 / D.b ^ 2 * D.rowDim) * (D.b ^ 3 / 8) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = D.rowDim * D.b / 2 := by field_simp [hb.ne'] <;> ring
    _ ≤ D.rowDim * (D.logB * D.budget) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (by norm_num)
  nlinarith only [paired, hcost]

/-- S34P.05 exact-long with the binders and coefficient of the frozen target. -/
theorem long_forms_independent : long_forms_independent_target := by
  intro P D n y δ V hi hnear hI hy
  have h := long_forms_five_halves_via_trace D y δ V hi hnear hI hy
  have hL : 0 < D.logB * D.budget := Data.HasLogBound.pos D
  have hdL : 0 ≤ (D.rowDim : ℝ) * (D.logB * D.budget) := by positivity
  nlinarith only [h, hdL]

open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34

theorem data_rowdim_pos_for_exact_covolume : data_rowdim_pos_for_exact_covolume_target :=
  fun D => D.m47_actual_positive_row_candidate

/-- The exact short-family interface can receive any normalization,
including a future independent construction on the actual served columns. -/
theorem short_family_covolume_of_normalization
    (hN : ∀ (P : Parameters) (D : Data P), Nonempty (M48Normalization D)) :
    short_family_covolume_independent_target := by
  intro P D
  exact m48_exact_short_of_enough_normalization D (hN P D) D.m47_exact_enough_candidate

/-- Same short-family statement, with the marked-prime and level-prime inputs
of the hybrid normalization credited explicitly. -/
theorem short_family_covolume_via_hybrid : short_family_covolume_independent_target :=
  short_family_covolume_of_normalization fun _ D => ⟨(exists_m48_hybrid_normalization D).choose⟩

theorem long_forms_independent_selected_quotient : long_forms_independent_selected_quotient_target := by
  intro P D
  obtain ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hw,_,hl,_⟩ := joint_covolume_receipt_exact P D
  exact ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,hw,hl⟩

theorem joint_aggregate_supply : joint_aggregate_supply_target := by
  intro P D
  obtain ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hw,hs,_,hbudget⟩ := joint_covolume_receipt_exact P D
  exact ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hs,hw,hbudget⟩

/-- Factor the upper so that an independent short-family proof can replace the
hybrid one without changing the positive row bound or arbitrary-prefix long. -/
theorem prime_error_via_joint_covolume_of_short (hs : short_family_covolume_independent_target)
    (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in Filter.atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  have star : StarSupply := fun P D =>
    star_of_exact_covolume P D (data_rowdim_pos_for_exact_covolume D) (hs D)
      (fun _ y δ V => long_forms_independent D y δ V)
  exact parameter_upper_of_star m51_signed_selector_candidate star P ε h.1 h.2

theorem prime_error_via_joint_covolume_hybrid (P : Parameters) {ε : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in Filter.atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) :=
  prime_error_via_joint_covolume_of_short short_family_covolume_via_hybrid P h

theorem prime_error_via_joint_covolume_aggregate (P : Parameters) {ε : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in Filter.atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  have star : StarSupply := fun P D =>
    star_of_aggregate_receipt D (aggregate_supplier_of_full_receipts joint_aggregate_supply P D)
  exact parameter_upper_of_star m51_signed_selector_candidate star P ε h.1 h.2

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
