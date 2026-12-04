import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34ActualChain
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35MetricCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitCore
import Zeta23Arithmetic.New.Rows.RowVolume

/-! M35 literal row restriction and distinguished theta metric. The source
triangle and level comparisons are retained (Alpöge / Claude / Anthropic,
Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207).
No all-embeddings or height conclusion. Uncompiled. -/
noncomputable section
open Module Fintype Space LevelPlaces ComplexInnerProductSpace
open scoped InnerProductSpace
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

/-- Embed the actual principal-level base into the false triangle base;
only the trivial character's presentation differs. -/
def m35BaseInclusion : D.principalForms (D.spaceY 0) →ₗᵢ[ℂ] D.triBase false where
  toLinearMap := {
    toFun := fun x => ⟨x.1,by
      change x.1 ∈ levelSpace _ D.chosenLevel
      apply mem_levelSpace.mpr
      intro k
      simpa using (mem_levelSpace.mp x.2) k⟩
    map_add' := by intro x y; apply Subtype.ext; rfl
    map_smul' := by intro c x; apply Subtype.ext; rfl }
  norm_map' := by intro x; rfl

/-- The actual row map, with its original Petersson norm. -/
def m35RowBaseInclusion : D.rows →ₗᵢ[ℂ] D.triBase false :=
  D.m35BaseInclusion.comp D.rows.subtypeₗᵢ

/-- Actual theta injectivity; do not invoke the old row-positivity or
spread theorem. -/
lemma m35_theta_injective : Function.Injective (D.Θ 1) :=
  D.m47_theta_injective

/-- Full physical Gram price on the actual rows, with unknown phase
absorbed only through the norm of the common scalar. All local-word
and ordered triangle candidates are charged. -/
lemma m35_actual_rows_metric_candidate :
    ∃ t : ℝ, 0<t ∧ ∀ x : D.rows,
      (198/199:ℝ)*t*‖x‖^2≤‖D.Θ 1 x‖^2 ∧
      ‖D.Θ 1 x‖^2≤(200/199:ℝ)*t*‖x‖^2 := by
  obtain ⟨S,c,K,hf,hchain⟩ := D.m34_actual_chain_factors
  let e : ℝ := 1/(200*(D.m:ℝ))
  have hm : 0<D.m := (by decide : 0<10000).trans_le D.le_m
  have he : 0≤e := by dsimp [e]; positivity
  have hm' : (1:ℝ)≤D.m := by exact_mod_cast (show 1≤D.m by omega)
  have he1 : e≤1 := by
    dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hbudget : (D.m:ℝ)*e≤1/200 := by
    dsimp [e]; have hn : (D.m:ℝ)≠0 := by exact_mod_cast hm.ne'
    field_simp [hn] <;> ring_nf
  let A := m33OrderedGram S D.m 0
  let C := m35OrderedScalar c D.m 0
  have hprod (y : D.triBase false) : ‖A y-C • y‖≤‖C‖*(1/199:ℝ)*‖y‖ := by
    have H := (m35_ordered_perturbation S c e he D.m 0 (fun j _ hj=>hf j (by simpa using hj)) y).2
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (m35_product_error_price D.m e he he1 hbudget) (norm_nonneg C)) (norm_nonneg y))
  let L : ℂ := (stdLevelIndex (levelOf _ (D.lastResLevel (1:D.MFoldTwist))) : ℂ)*
    (card (WeylIndex (D.Y D.m) D.columnsY):ℂ)
  let B := D.m35RowBaseInclusion
  have H (x y : D.rows) : ⟪D.Θ 1 x,D.Θ 1 y⟫_ℂ = L*K*⟪B x,A (B y)⟫_ℂ := by
    change ⟪D.iotaAtLevel 1 x.1,D.iotaAtLevel 1 y.1⟫_ℂ = _
    rw [D.inner_iotaAtLevel 1]
    have hh := hchain (B x) (B y)
    change ⟪weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m x.1.1,
      weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m y.1.1⟫_ℂ = _ at hh
    rw [hh]
    simp only [L,mul_assoc,A]
  have hinner (x : D.rows) : ‖⟪D.Θ 1 x,D.Θ 1 x⟫_ℂ-(L*K*C)*⟪x,x⟫_ℂ‖≤
      ‖L*K*C‖*(1/199:ℝ)*‖x‖^2 := by
    rw [H]
    have hB := B.inner_map_map x x
    rw [←hB]
    rw [show L*K*⟪B x,A (B x)⟫_ℂ-L*K*C*⟪B x,B x⟫_ℂ =
      (L*K)*(⟪B x,A (B x)⟫_ℂ-C*⟪B x,B x⟫_ℂ) by ring,norm_mul]
    have hh := mul_le_mul_of_nonneg_left (m35_pairing_error A C (1/199) hprod (B x) (B x)) (norm_nonneg (L*K))
    simpa only [B.norm_map,norm_mul,pow_two,mul_assoc] using hh
  apply m35_metric_positive_scale (D.Θ 1) D.m35_theta_injective (L*K*C)
  intro x
  obtain ⟨hlo,hup⟩ := m35_positive_metric_of_pairing (D.Θ 1) (L*K*C) (1/199) hinner x
  constructor
  · convert hlo using 1 <;> ring
  · convert hup using 1 <;> ring
end Data
