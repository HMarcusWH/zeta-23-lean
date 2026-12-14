/-
Portions adapted from Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0, as relocated in
Zeta23Arithmetic/New/Endgame/LongForms.lean and New/ArithmeticOnly.lean.
The original proof constants for enough forms, short-family covolume, star
and the arithmetic upper are not invoked by these factored deductions.
-/
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S4.HeightCancellation
import Zeta23Arithmetic.Research.Step4Compression.S4.DefectHeight
import Zeta23Arithmetic.Research.Step4Compression.S4Q.QuotientCompletion
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.AggregateCovolume
import Zeta23.Step4Compression.Weighted.CompleteWindow

noncomputable section
open DirichletCharacter Real Finset Filter Data Parameters ZMod Module
open LinearMap Submodule LevelPlaces.LevelForm
namespace Zeta23Arithmetic.Research.Step4Compression.Common

/-- S3's narrow receiver retains the original short-form supplier.
The enough-forms theorem is an explicit hypothesis. -/
theorem short_family_of_enough (P : Parameters) (D : Data P)
    (henough : ExactEnough D) : ExactShort D := by
  obtain ⟨⟨q,q0,B,hB,⟨S,hS,sp,size⟩,index⟩,-,-,t,ht,big⟩ :=
    D.short_forms, henough
  let Y := Set.image2 (B ·) t S
  obtain ⟨y,hy,-,i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  rw [(by simp [Y,← Set.iUnion_image_left,span_iUnion₂,sp]
          simp [hB,range_smul,q0.ne'] : iSup _ = span ℂ Y)] at big
  exact ⟨_,y,i,big,⟨_,mul_le_mul_of_nonneg_right ht (HasLogBound.pos D).le,index t _ y
    (Set.image2_subset_left hS <| hy ·)⟩,fun σ => covolumeSq_le
    (have ⟨s,_,φ,h,e⟩ := hy ·; by simpa [e] using size φ h s σ)⟩

/-- Exact old short/long interfaces, positive row dimension supplied anew.
The original coarse estimate remains a named, retained dependency. -/
theorem star_of_exact_covolume (P : Parameters) (D : Data P)
    (hrow : 0<D.rowDim) (hshort : ExactShort D) (hlong : ExactLong D) :
    StarBound D := by
  rcases hshort with ⟨n,y,i,big,⟨δ,index,I⟩,short⟩
  have d0 : (0:ℝ)<D.rowDim := mod_cast hrow
  set d := (D.rowDim:ℝ)
  set L := D.logB*D.budget
  set h := D.mainHeight-D.m*D.remainder+L with def_h
  have crude : -h≤D.b^2*D.x^99 := by
    grw [def_h,← abs_mainHeight_add_remainder_le,← neg_le_abs,← le_abs_self,
      ← (HasLogBound.pos D : 0<L)]
    simp
  have both : d*(D.mainHeight-3*L)≤d*(D.mainHeight-D.m*D.remainder+L+
      4*D.x^99+10*log (1+D.b^2)*D.budget) := calc
    _ ≤ d*h+(d-n)*(-h)+2*δ :=
      (hlong n y δ ((n : ℝ) * h) i big I short).trans_eq (by ring)
    _ ≤ d*h+4/D.b^2*d*(D.b^2*D.x^99)+2*(5*d*log (1+D.b^2)*D.budget) := by
      have hMissing : 0 ≤ d - (n : ℝ) :=
        sub_nonneg.2 (mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank :
          (n:ℝ)≤D.rowDim)
      grw [crude,index,show d-n≤4/D.b^2*d by linarith]
    _ = _ := by rw [def_h]; field [exp_ne_zero]
  calc
    D.m*D.remainder ≤ 4*L+4*D.x^99+10*log (1+D.b^2)*D.budget := by
      linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := D.le_of_hasLogBound

/-- Factored second-scale argument. Both the actual star supplier and
signed selector are explicit inputs. The old star and upper are not used. -/
theorem parameter_upper_of_star (selector : SignedSelector) (star : StarSupply) :
    ParameterUpper := by
  intro P ε h0 h1
  have h : 0<ε/6 ∧ ε<1/100 := ⟨h0,h1⟩
  have W := selector _ _ _ _
    (isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d 0).coprime_mul_right)
    (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left)
  filter_upwards [h.elim (exists_data P),
    tendsto_log_atTop.const_mul_atTop (r:=1e6) (by bound) W]
    with x ⟨D,_,_,l,e,H'⟩ W'
  subst x; simp only [log_exp,Set.mem_preimage,← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  obtain ⟨u,⟨a,b⟩,w⟩ := W' (towerDeg D.s / #D.thick) ⟨by bound,D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b,l] <;> grind}
  have := D'.hasLogLower_of_le H'
  have hstar : D'.m*D'.remainder≤D'.logB^2*D'.budget := star P D'
  calc
    primeError P.d P.N₀ D.x = D'.m*D'.remainder/D'.m/D'.a/#D.thick+
        (primeError P.d P.N₀ D'.x₁-towerDeg D.s/#D.thick*primeError P.d 1 D'.x₁) := by
      simp [remainder_eq,tops,card_placeClass_eq,field,HasLogBound.pos D',ne_of_gt]
    _ ≤ D'.logB^2*D'.budget/D'.m/D'.a/#D.thick+exp (-(1e6*D.logX)) := by
      grw [hstar,w]
    _ ≤ _ := D'.le_of_hasLogBound (by grind)

/-- Explicit historical-selector alternative, not a GWIN compression. -/
theorem retained_selector : SignedSelector := by
  intro E E' r r' h h'
  exact h.exists_window_sub_mul_le h'

theorem rh_of_star_supply (h : StarSupply) : RiemannHypothesis :=
  Zeta23.Step4Compression.Weighted.rh_of_principal_upper_family
    (Zeta23.Step4Compression.Weighted.principal_upper_family_of_parameter_upper
      (parameter_upper_of_star retained_selector h))

theorem lower_of_height_receipt (D : Data P) (V δ price : ℝ)
    (h : HeightReceipt D V δ price) :
    D.rowDim*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+price := by
  obtain ⟨θ,_,hz,hzθ,hrec,hf⟩ := h
  exact Zeta23Arithmetic.Research.Step4Compression.S4.defect_priced_height_cancel
    D.rowDim D.mainHeight (D.logB*D.budget) V δ price
    (fun ι=>D.𝔷 (θ ι)) (D.𝔷 (1:D.MFoldTwist)) hz hzθ hrec hf

theorem star_of_defect_receipt (D : Data P) (h : DefectReceipt D) : StarBound D := by
  obtain ⟨n,k,y,V,δ,K,J,hn,hk,hi,hI,hV,hs,hh,hB⟩ := h
  have hdim : (n:ℝ)+k=D.rowDim := by exact_mod_cast hk
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hlow := lower_of_height_receipt D V δ (k*K+J) hh
  have hb : (n:ℝ)*(D.m*D.remainder)≤
      (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+J+k*(K-D.mainHeight) := by
    apply S4.defect_priced_scalar_bound n D.rowDim k D.mainHeight
      (D.logB*D.budget) V δ K J (D.m*D.remainder)
    · positivity
    · positivity
    · positivity
    · exact hdim
    · linarith only [hlow]
    · exact hs
  exact S4.star_of_defect_budget _ _ _ _ hn' hb hB

theorem star_of_quotient_receipt (D : Data P) (h : QuotientReceipt D) : StarBound D := by
  obtain ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,hV,hs,hh,hB⟩ := h
  have hdim : (n:ℝ)+k=D.rowDim := by exact_mod_cast hk
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hlow := lower_of_height_receipt D V δ (Q+k*g) hh
  have hl : (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+Q+k*g := by
    linarith only [hlow]
  have hb := S4Q.quotient_priced_scalar_bound n D.rowDim k D.mainHeight
      (D.logB*D.budget) V δ Q g (D.m*D.remainder) hdim hl hs
  exact S4.star_of_defect_budget _ _ _ _ hn' hb hB

theorem star_of_aggregate_receipt (D : Data P) (h : AggregateReceipt D) : StarBound D := by
  obtain ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hV,hs,hh,hB⟩ := h
  have hdim : (n:ℝ)+k=D.rowDim := by exact_mod_cast hk
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hlow := lower_of_height_receipt D V δ (Q+k*g) hh
  have hl : (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+Q+k*g := by
    linarith only [hlow]
  have hb := S34Plus.aggregate_covolume_budget_cancel n D.rowDim k D.mainHeight
      (D.logB*D.budget) V δ Q g J (D.m*D.remainder) hdim hs hl
  exact S34Plus.star_of_aggregate_budget _ _ _ _ hn' hb hB

end Zeta23Arithmetic.Research.Step4Compression.Common
