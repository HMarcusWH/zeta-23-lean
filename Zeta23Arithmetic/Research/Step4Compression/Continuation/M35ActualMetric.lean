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
    toFun := fun x => ⟨x.1, fun k => x.property k⟩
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

/-- Transfer the common scale along an isometric inclusion before specializing
the source and target to the two Petersson spaces. -/
private theorem m35_scale_of_chain {W U V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : W →ₗ[ℂ] V) (hinj : Function.Injective T) (B : W →ₗᵢ[ℂ] U)
    (A : End ℂ U) (q c : ℂ)
    (hchain : ∀ x : W, ⟪T x,T x⟫_ℂ = q * ⟪B x,A (B x)⟫_ℂ)
    (hprod : ∀ y : U, ‖A y-c • y‖ ≤ ‖c‖*(1/199:ℝ)*‖y‖) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : W, (198/199:ℝ)*t*‖x‖^2 ≤ ‖T x‖^2 ∧
      ‖T x‖^2 ≤ (200/199:ℝ)*t*‖x‖^2 := by
  have hinner (x : W) :
      ‖⟪T x,T x⟫_ℂ-(q*c)*⟪x,x⟫_ℂ‖ ≤ ‖q*c‖*(1/199:ℝ)*‖x‖^2 := by
    rw [hchain, ← B.inner_map_map x x]
    rw [show q*⟪B x,A (B x)⟫_ℂ-q*c*⟪B x,B x⟫_ℂ =
      q*(⟪B x,A (B x)⟫_ℂ-c*⟪B x,B x⟫_ℂ) by ring, norm_mul]
    have h := mul_le_mul_of_nonneg_left
      (m35_pairing_error A c (1/199) hprod (B x) (B x)) (norm_nonneg q)
    simpa only [B.norm_map, norm_mul, pow_two, mul_assoc] using h
  apply m35_metric_positive_scale T hinj (q*c)
  intro x
  simpa only [show (1:ℝ)-1/199 = 198/199 by norm_num,
    show (1:ℝ)+1/199 = 200/199 by norm_num] using
    m35_positive_metric_of_pairing T (q*c) (1/199) hinner x

/-- Compose the ordered Gram estimate and the two pairing identities on abstract spaces. -/
private theorem m35_scale_from_factors {W U V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : W →ₗ[ℂ] V) (B : W →ₗᵢ[ℂ] U) (pair : U → U → ℂ)
    (L : ℂ) (m : ℕ) (hm : 0 < m) (hinj : Function.Injective T)
    (htransfer : ∀ x : W, ⟪T x,T x⟫_ℂ = L * pair (B x) (B x))
    (hfactors : ∃ (S : ℕ → End ℂ U) (c : ℕ → ℂ) (K : ℂ),
      (∀ i < m, ∀ y : U, ‖S i y-c i • y‖ ≤ ‖c i‖*(1/(200*(m:ℝ)))*‖y‖) ∧
      ∀ x y : U, pair x y = K * ⟪x, m33OrderedGram S m 0 y⟫_ℂ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : W, (198/199:ℝ)*t*‖x‖^2 ≤ ‖T x‖^2 ∧
      ‖T x‖^2 ≤ (200/199:ℝ)*t*‖x‖^2 := by
  obtain ⟨S,c,K,hf,hchain⟩ := hfactors
  let e : ℝ := 1 / (200 * (m : ℝ))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by
    dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hbudget : (m:ℝ)*e ≤ 1/200 := by
    dsimp [e]; have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    exact le_of_eq (by field_simp [hn])
  let A := m33OrderedGram S m 0
  let C := m35OrderedScalar c m 0
  apply m35_scale_of_chain T hinj B A (L*K) C
  · intro x
    rw [htransfer x,hchain (B x) (B x),mul_assoc L K]
  · intro y
    have h := (m35_ordered_perturbation S c e he m 0
      (fun j _ hj => hf j (by simpa only [Nat.zero_add] using hj)) y).2
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (m35_product_error_price m e he he1 hbudget) (norm_nonneg _))
      (norm_nonneg _))

/-- The scalar comparison uses the same underlying form in both level presentations. -/
private theorem m35_row_base_val (x : D.rows) :
    (D.m35RowBaseInclusion x).1 = x.1.1 := rfl

/-- Full physical Gram price on the actual rows, with unknown phase
absorbed only through the norm of the common scalar. All local-word
and ordered triangle candidates are charged. -/
lemma m35_actual_rows_metric_candidate :
    ∃ t : ℝ, 0<t ∧ ∀ x : D.rows,
      (198/199:ℝ)*t*‖x‖^2≤‖D.Θ 1 x‖^2 ∧
      ‖D.Θ 1 x‖^2≤(200/199:ℝ)*t*‖x‖^2 := by
  letI : NormedAddCommGroup (↥(D.principalForms (D.spaceY 0))) :=
    (D.principalForms (D.spaceY 0)).normedAddCommGroup
  letI : InnerProductSpace ℂ (↥(D.principalForms (D.spaceY 0))) :=
    Submodule.innerProductSpace (D.principalForms (D.spaceY 0))
  let L : ℂ := (stdLevelIndex (levelOf _ (D.lastResLevel (1:D.MFoldTwist))) : ℂ)*
    (card (WeylIndex (D.Y D.m) D.columnsY):ℂ)
  let pair (x y : D.triBase false) : ℂ :=
    ⟪weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m x.1,
      weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m y.1⟫_ℂ
  apply @m35_scale_from_factors (↥D.rows) (↥(D.triBase false))
    (LevelPlaces.LevelForm _ _ (D.lastLevelChar (1 : D.MFoldTwist)) D.columnsY (D.lastEntry D.m))
    D.rows.normedAddCommGroup (Submodule.innerProductSpace D.rows)
    (D.triBase false).normedAddCommGroup (Submodule.innerProductSpace (D.triBase false))
    inferInstance inferInstance
    (D.Θ (1 : D.MFoldTwist)) D.m35RowBaseInclusion pair L D.m
    ((by decide : 0 < 10000).trans_le D.le_m) D.m35_theta_injective _ D.m34_actual_chain_factors
  intro x
  dsimp only [pair]
  rw [m35_row_base_val]
  exact D.inner_iotaAtLevel (1 : D.MFoldTwist) x.1 x.1
end Data
