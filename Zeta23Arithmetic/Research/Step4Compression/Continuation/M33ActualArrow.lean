import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33ActualArrowDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33VacuumSource
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33PairingTail

/-! M33 actual first-arrow source pairing with a still-explicit absolute
vacuum HasSum. Retained source formulas from Alpöge / Claude / Anthropic,
Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
No common-Hecke or determinant-value replacement. Uncompiled. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open ComplexInnerProductSpace Fintype Gf NumberField Matrix Space WeilData Module
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped InnerProductSpace

namespace Data
variable {P} (D : Data P)

/-- The actual field-degree and chain-size hypotheses of the vacuum price.
Use the retained Data scale typeclass rather than importing a generic
unbounded degree parameter. -/
lemma m33_degree_rank_budget : 10000 ≤ D.r ∧ 1 ≤ D.m ∧ D.m ≤ D.r ∧
    finrank ℚ D.E ≤ D.r^3 := by
  refine ⟨D.nat_le_of_hasLogBound, (show 1 ≤ 10000 by norm_num).trans D.le_m,
    D.nat_le_of_hasLogBound, ?_⟩
  rw [finrank_eq_two_mul_card_infinitePlace]
  exact (D.nat_le_of_hasLogBound : 2*D.f ≤ D.r^3)

/-- Actual source/target ranks at the first arrows. -/
lemma m33_first_arrow_ranks : card (D.GridIndex false 0 0) = D.r ∧
    card (D.GridIndex false 0 1) = 6*D.r := by
  simp [D.card_gridIndex,Data.t]
  <;> omega

/-- The chosen places occur in the modulus, so the identity coset
representative acts trivially at the actual base level. -/
lemma m33_arrow_identity_mem_level : (cosetRep D.m33ArrowIdentity).1 ∈
    (D.chosenLevel : Subgroup (Gf D.E (D.GridIndex false 0 0))) := by
  apply m33_identity_rep_levelOf D.chosen
  rintro w ⟨i,rfl⟩
  exact (places_levelModulus (S:=D.levelPlaces (1:D.MFoldTwist))).ge ⟨Sum.inl i,rfl⟩

lemma m33_arrow_identity_vacuum_norm (i : ℕ) :
    ‖D.m33ArrowVacuum i D.m33ArrowIdentity‖ = 1 := by
  exact m33_identity_vacuum_norm _ _ _

/-- Literal first-arrow pairing estimate, at the whole base space. The
absolute tail HasSum is the sole new arithmetic premise here. Keep the
source's C and residue-matrix cardinality; they form one scalar common
to the pairing. The conclusion does not assert a height bound. -/
lemma m33_first_arrow_pairing_candidate (i : ℕ) (hi : i < D.m) (δ : ℝ)
    (htail : HasSum (fun γ : D.m33ArrowCoset =>
        if γ = D.m33ArrowIdentity then 0 else ‖D.m33ArrowVacuum i γ‖) δ) :
    ∃ c : ℂ, ∀ x y : D.triBase false,
      ‖(D.triangleOrder false (1:D.MFoldTwist) 0 : ℂ) *
        ⟪D.triLift false 1 i 0 (D.triNegEquiv false i x),
          D.triLift false 1 i 0 (D.triNegEquiv false i y)⟫_ℂ - c*⟪x,y⟫_ℂ‖
        ≤ ‖c‖*δ*‖x‖*‖y‖ := by
  classical
  obtain ⟨C,hC⟩ := D.hasSum_inner_triLift false i hi
  let B : ℂ := card (D.GridIndex false 0 1 × D.GridIndex false 0 0 →
        (D.triangleModulus false (1:D.MFoldTwist)).ResRing)
  let scale : ℂ := C/B
  let v := D.m33ArrowVacuum i
  let γ0 := D.m33ArrowIdentity
  refine ⟨scale*v γ0,?_⟩
  intro x y
  let k (γ : D.m33ArrowCoset) : ℂ :=
    ⟪x.1,(D.gridSpace 0 false 0 0).formRep _ (cosetRep γ) y.1⟫_ℂ
  have hk (γ : D.m33ArrowCoset) : ‖k γ‖ ≤ ‖x‖*‖y‖ := by
    have hnorm : ‖(D.gridSpace 0 false 0 0).formRep _ (cosetRep γ) y.1‖ = ‖y.1‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ,Space.inner_formRep]
    exact (norm_inner_le_norm x.1 _).trans_eq (by rw [hnorm] <;> rfl)
  have hfix : (D.gridSpace 0 false 0 0).formRep _ (cosetRep γ0) y.1 = y.1 := by
    simpa [γ0] using y.2 ⟨(cosetRep γ0).1,D.m33_arrow_identity_mem_level⟩
  have hk0 : k γ0 = ⟪x,y⟫_ℂ := by dsimp [k]; rw [hfix] <;> rfl
  have hsum : HasSum (fun γ : D.m33ArrowCoset => scale*(v γ*k γ))
      ((D.triangleOrder false (1:D.MFoldTwist) 0 : ℂ) *
        ⟪D.triLift false 1 i 0 (D.triNegEquiv false i x),
          D.triLift false 1 i 0 (D.triNegEquiv false i y)⟫_ℂ) := by
    convert (hC (1:D.MFoldTwist) y).2 x using 1
    ext γ
    simp only [scale,B,v,m33ArrowVacuum,k,cosetTerm,Bool.not_false]
    ring
  have hh := m33_weighted_pairing_tail γ0 v k scale _ δ (‖x‖*‖y‖)
    (by positivity) hk hsum htail
  have hv : ‖v γ0‖ = 1 := D.m33_arrow_identity_vacuum_norm i
  rw [hk0,← mul_assoc] at hh
  rw [norm_mul,hv,mul_one]
  simpa only [mul_assoc] using hh

end Data
