import Zeta23.Step4Compression.Native.S5Prefix.CofactorBudget
import S5PCofactorBudgetExpected

/-! UNCOMPILED supplemental comparison probe.
Place the separate expected module on the authenticated stage's Lean search path.
These applications check the complete types, including every explicit hypothesis.
-/

example : S5PCofactorBudgetExpected.finiteCofactorBudget :=
  @Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_le_card_mul_prefixMaxAll_sq

example : S5PCofactorBudgetExpected.mertensCofactorBudget :=
  @Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_le_card_mul_mertens_bound_sq

example : S5PCofactorBudgetExpected.emptyCofactorBudget :=
  @Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_eq_zero_of_cofactorCutoff_le_one

#print axioms Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_le_card_mul_prefixMaxAll_sq
#print axioms Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_le_card_mul_mertens_bound_sq
#print axioms Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_eq_zero_of_cofactorCutoff_le_one
