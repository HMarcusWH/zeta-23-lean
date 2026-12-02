# M29 — first exact-diagnostic repair tranche (2026-12-02)

**Scope:** Uncompiled candidate repairs; RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN. The active PR #333 and M27 staging head are preserved. No status promotion. No inherited mathematical source modified relative to the original PR base.

Five completed failed jobs from run 46774280741 on e6e1eee9736567a8a3b1c02de3c4c725a26f4a17 supplied the actual generic/native stock/fresh-repeat and generic continuation diagnostics. The two source jobs passed. This tranche corrects 11 expected-statement source files (whitespace and reserved lambda binder escaping only; frozen in two prior commits) and 19 source modules. Main repair classes:
- Correct order cancellation by explicit positive product rather than the obsolete mul_le_mul_left iff spelling.
- Repair projector trace/idempotence API, submodule inclusions, and scalar trace identities against the host Mathlib pin. Preserve all spectral hypotheses and range identities.
- Preserve the exact finite greedy inequality by explicit algebra rather than comparing differently associated divisions.
- Keep the singular prefix and full PSD Schur determinant branches. Repair reserved identifiers, submatrix transport and tactic sequencing.
- Native: explicit parentheses/application whitespace and relational tokens, background linearity, set-integral addition, contradictory bound in the L1 quotient proof, finite induction hypothesis, opposed-product sign cases, powerset and true gcd-divisor expansion.
- M20: corrected square-root API, positive test rank in the margin, and explicit normalized scalar coefficient gap 2401/5000 > 12/25. Original two theorem headers and independent statement file are unchanged; historical M15 intake manifest is retained, with a restricted exact source-blob supersession.

M29_REPAIRS.json and the extended source gate pin all changed sources to the prior repair commit, restrict the metadata delta, preserve the original 186 units/155 contracts, retain historical intake and expected-source pins and reject nonlexical statement changes. A successful source gate is not proof qualification. The new draft repair PR targets the M27 staging branch, not main. Its four isolated replay scopes are generic original, native original, generic continuation, compact population. No fresh local Lean is available and no pass is asserted until actual hosted results. Compact core/attributed and independent/alternate-kernel checks remain separate. The original source failures may reveal further dependent errors after these corrections.

M28 spectral and joint research remains a separate uncompiled package. The independent single-cofactor sawtooth signed far covariance and actual theta relative-metric estimate remain open. No old arithmetic upper or terminal used to replace them.
