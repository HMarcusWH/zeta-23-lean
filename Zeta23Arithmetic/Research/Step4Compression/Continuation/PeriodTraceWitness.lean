/-
Copyright 2026 Anthropic, PBC. Apache License, Version 2.0.
Coefficient normalization adapted from Alpöge / Claude / Anthropic,
lsernau/grh-lean, 72fead102f663d5c7a407964a13dc0cf9d977207,
via the project's M22AttributedGeneratorRefactor. The local and ordinary
end-period estimates below come from the labelled finite trace. The grid
surjection, grid-period climb, short-grid span and dual tests are retained.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PeriodTraceEstimates
import Zeta23Arithmetic.Research.Step4Compression.Continuation.RelativePeriodCompletion

noncomputable section
open Fintype Function Matrix MeasureTheory Real Space Submodule Data Parameters LinearMap
open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

set_option maxHeartbeats 16000000 in
/-- Construct principal generators with one period at all places from the
trace estimates and the retained grid coefficient identity. -/
theorem trace_admissible_generators_span (D : Data P) :
    ∃ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) ∧
      span ℂ (admissiblePeriodGenerators D c) = ⊤ := by
  unfold admissiblePeriodGenerators
  choose Λ q g α r R J using D.exists_isTidy_integral_eq_gridPeriod
  choose N n C B using D.trace_period_integral
  choose c hc H using D.gridPeriod_climb le_rfl
  choose Φ hΦ H using H _ Λ q
  choose A L l m o using
    exists_dual_pairing_of_isHCParam D.isHCParam_Y ((D.endWeightData _).2.2.2 0 bot_le)
  choose β H using H _ (D.gridPeriod_eq_endPeriod Φ) g
  use c, hc, eq_top_mono ?_ R
  simp_rw [H] at J; set β := α * β
  choose t f using show Associated β (β / β) by by_cases β = 0 <;> simp [*]
  choose a b _ using boxes_endWeightData_le
  let e := (D.gridSpace 0 ..).algFormEquiv ((D.endWeightData true).2.2.2 0 bot_le)
    (principalLevel _ D.gridLevelGen)
  let ξ ϑ x v : levelSpace (algFormRep (D.endWeightData false).1 (endDetExp false 0))
    (levelY ϑ D.m) := deltaForm _ _ 1 x v
  let Ξ ϑ x v := (D.endToAlgForm false).symm (ξ ϑ x v).1
  have h' ϑ x v : D.endToAlgForm _ (Ξ ϑ x v) = _ := (endToAlgForm ..).4 _
  erw [r.range_eq_map, ← e.range, e.range_eq_map, ← span_isShort_eq_top (B :=
    (D.x ^ 99 * D.b ^ 2).exp) (classAut_eq_bot_of_le_chosenLevel (principalLevel_le_chosenLevel
    piGBar_dvd_gridLevelGen) (a _ zero_le)) P.cycloConductor_mem_different (by grw [b, a] <;> simp)
    (by grw [shortBasisConst, a _ zero_le]; exact le_exp_of_log_le D.le_of_hasLogBound), Submodule.map_span,
    e.image_eq_preimage_symm, Submodule.map_span_le]
  have E ϑ x v (φ : D.gridLevelForms _) : FixedByEndLevels ϑ (·.rec (Ξ ϑ x v) φ.1) := Bool.rec
    (h' .. ▸ levelSpace_anti (Subgroup.map_mono fun k b ↦ funext fun i ↦ by simpa using! (congrArg
    (·.1.map (modulusResidue _ (places_levelModulus.ge ⟨i, rfl⟩))) b)) (ξ ..).2)
    (levelSpace_anti (endLevel_le_principalLevel ..) (e.symm φ).2)
  have δ (η : ℤ) ϑ x v φ : v ⬝ᵥ A.map (↑) *ᵥ (((c ϑ).1 / c 1) • D.ι ϑ ((t.1 * c 1 * η * N / card
    (WeylIndex (D.Y D.m) D.columnsY)) • r φ)).1 x =
    η * (β / β * (N * endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1))) := by
    obtain ⟨p, q⟩ := J ϑ (Ξ ϑ x v) φ, ((D.iotaAtLevel ϑ (r φ)).algFormRep_eq_self_of_mem (k := ·))
    erw [← ofAlgForm_toAlgForm D.isHCParam_Y (liftChainY _ _ _),
      integral_mul_eq_classIntegral D.isHCParam_Y (D.levelY ϑ _) (isAutomorphic_algFormCoeff _) _
      (l _ _), classIntegral_eq_classSum, classSum_deltaForm fun _ ↦ .mk' (· ⬝ᵥ _) (by simp)] at p
    simpa [← f, n, field, -card_pi, mul_comm (c ϑ).1, mul_assoc] using! congr(η * N * $p)
    intros; rw [levelSpace_smoothFormRep_apply (χ := 1) (by simpa)]; simpa using! L ..
    intro _ h g; simpa using! congr($((ξ ..).2 ⟨_, h⟩).1 g ⬝ᵥ _ *ᵥ $(q _ h).1 g)
  refine fun φ k ↦ (smul_mem_iff _ ?_).1 (subset_span ⟨fun ϑ p _ _ q ↦
    weylGauge_le_one_of_integralAbove _ fun x _ i ↦ congr($(mul_left_cancel₀ (by simp)
    (congr($(m.choose_spec _) i).symm.trans (δ ..))) ∈ embValRing).mpr (mul_mem
    (by simp [div_self_le_one]) (B (hΦ ϑ) (E ϑ x _ φ) q (Bool.rec (fun y ↦ h'
    .. ▸ (weylGauge_deltaForm_le (by simp)).trans <| by simp [IsUltrametricDist.norm_intCast_le_one,
    weylGauge_le_one_iff, *]) (by simpa using! k.1 p ·)))), fun σ x ↦ (o _).elim fun w ⟨u, v⟩ ↦
    u ▸ ?_⟩)
  simp [n, -card_pi]
  have s := D.trace_period_norm_at_generator_scale (hΦ 1) (E 1 x (σ.symm ∘ w) φ) σ (B := (ite · (D.x ^ 99 * D.b ^ 2).exp
    (weylNormSq w))) (Bool.rec (fun _ ↦ h' .. ▸ (weylNormSq_deltaForm_le (by simp) ..).trans
    (by simp [D.classAut_eq_bot_of_le_chosenLevel (levelY_le_chosenLevel ..) (a false zero_le),
    comp_def])) (k.2 σ))
  have e := congr(‖$((PolyRep.coe_weylNormSq w).trans ((v w).symm.trans (.trans
    (by simp [dotProduct, mulVec]; rfl) congr(σ $(δ _ 1 _ (σ.symm ∘ w) _)))))‖).le
  simp [abs_of_nonneg, ← mul_assoc, le_of_lt] at e s
  nth_grw 1 [hookNumber_le (by exact b false zero_le), div_self_le_one, s, C, ← mul_assoc,
    ← mul_assoc, mul_right_comm] at e
  exact (sqrt_le_iff.1 (div_sqrt ▸ div_le_of_le_mul₀ (by simp) (by positivity) e)).2.trans
    (le_exp_of_log_le (by simpa [log_mul, ← exp_half, NeZero.ne] using D.le_of_hasLogBound))


/-- The period may be chosen even before choosing the prefix. -/
theorem trace_common_period (D : Data P) :
    ∃ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) ∧
      ∀ {n : ℕ} (y : Fin n → D.rows), span ℂ (Set.range y ∪
        D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) = ⊤ := by
  obtain ⟨c, hc, hspan⟩ := trace_admissible_generators_span D
  refine ⟨c, hc, ?_⟩
  intro n y
  have himage : span ℂ (D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) = ⊤ :=
    ((hspan ▸ span_image (D.goodProjTranslate 1)).trans
      (by simp [range_smul, NeZero.ne, Module.End.one_eq_id] <;> rfl))
  apply top_unique
  calc
    ⊤ = span ℂ (D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) := himage.symm
    _ ≤ _ := span_mono (fun _ hx => Or.inr hx)

/-- After the trace-backed generator construction, an independently
supplied strong prefix suffices on each actual datum. -/
theorem taggedSupply_iff_strong_prefix_via_trace :
    M50TaggedSupply ↔ ∀ (P : Parameters) (D : Data P), Nonempty (M48StrongPrefix D) := by
  constructor
  · intro supply P D
    obtain ⟨r⟩ := supply P D
    exact ⟨r.prefix⟩
  · intro supply
    apply taggedSupply_iff_relative_coverage.mpr
    intro P D
    obtain ⟨c, hc, hspan⟩ := trace_common_period D
    obtain ⟨p⟩ := supply P D
    exact ⟨p, c, hc, hspan p.w.basis.y⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
