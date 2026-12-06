import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34SmithWord
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34SaturationCore

/-! M34 determinant valuation of the same Smith word. Source identities
from FiniteMultiplier.lean, attributed to Alpöge / Claude / Anthropic,
Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
No assumed equality of the two indices at each split place. Uncompiled. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued WithZero WeilData
open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

/-- Literal source saturation at a finite place. The valuation of the
saturating determinant is precisely the total negative Smith exponent.
This lemma keeps the same a supplied by m34_smith_word. -/
theorem m34_local_sat_det (b : GL n (𝔸f E)) (w : FinPlace E)
    (k l : GL n (LocField w)) (a : n → ℤ)
    (hk : k ∈ Kw n w) (hl : l ∈ Kw n w)
    (hb : b.map (evalAt w) = k*diagGL (fun i => (uniformizer w)^(a i))*l) :
    v (((saturatingElem b).1.1.det) w) =
      WithZero.exp (-((∑ i : n,(-a i).toNat):ℤ)) := by
  classical
  let d (i : n) := (uniformizer w)^(a i)
  let u (i : n) := m34SatUnit (LocInt w).1 (d i)
  have hd (i : n) : (d i).1 ∈ LocInt w ∨ ((d i)⁻¹).1 ∈ LocInt w :=
    by simpa using (LocInt w).mem_or_inv_mem (d i).1
  have hS := m34_sat_diagonal (LocInt w).1 d hd
  have hT := m34_sat_integral_transport (LocInt w).1 (diagGL d) (diagGL u) k l hS hk hl
  rw [Sat.v_det_saturatingElem hb hT]
  have hval (i : n) : v (u i).1 = WithZero.exp (-(((-a i).toNat):ℤ)) := by
    have H : (d i).1 ∈ LocInt w ↔ 0 ≤ a i := by
      change v (d i).1 ≤ 1 ↔ _
      rw [m34_uniformizer_valuation]
      simpa using (show -a i ≤ 0 ↔ 0 ≤ a i by omega)
    by_cases h : 0 ≤ a i
    · simp [u,m34SatUnit,H,h,Int.toNat_of_nonpos (show -a i ≤ 0 by omega)]
    · have h' : 0 ≤ -a i := by omega
      have hu : u i = (d i)⁻¹ := if_neg (mt H.mp h)
      rw [hu]
      change v (((uniformizer w ^ a i)⁻¹ : (LocField w)ˣ).1) = _
      rw [← _root_.zpow_neg, m34_uniformizer_valuation, Int.toNat_of_nonneg h']
  have hdet : v (l⁻¹).1.det=1 := (mem_intGL_iff_det.mp (inv_mem hl)).2
  simp only [Units.val_mul,Matrix.det_mul,map_mul,hdet,one_mul,coe_diagGL,Matrix.det_diagonal,map_prod,hval]
  symm
  induction (Finset.univ : Finset n) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_add, WithZero.exp_add, ih]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
