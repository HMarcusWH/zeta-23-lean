# Riemann project: contributor and agent entry point

Read [README.md](README.md), [docs/CURRENT_STATE.md](docs/CURRENT_STATE.md),
[docs/AGENT_GUIDE.md](docs/AGENT_GUIDE.md) and the relevant package contract.
Use the [latest-edition index](papers/README.md#latest-editions) for individual papers, the
[4 December referee edition](papers/2026-12-04/master/README.md) for the four master volumes,
and the [current state](docs/CURRENT_STATE.md) for verified revisions. The [correspondence report](papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md)
identifies both native terminals checked in the archived Lean and Nanoda run.
The [21 November 2026 archive](https://github.com/HMarcusWH/zeta-23-lean/tree/7597acdba0c7d0a81b8c3a5f229598e3f9b74ac9) remains a frozen historical reference.
Check each receipt against its own staged source and declarations. RH, C1 and Step 4 remain
OPEN under manual admission. Documentation work does not promote a theorem.
Consult the source validator for the checkpoint being reproduced. Keep historical
contracts, theorem bodies and generated receipts intact.

For the 27 December [native Step 4 profile](research/NativeTensorStep4/README.md), verify S5 first, C1 separately and the generated pair last. Keep the [two native receipts](verification/native-tensor-step4/README.md) and the [six-route archive](verification/rh-six/README.md) bound to their own sources. Only the generated-pair root reaches stock RH in the native profile. The historical admission rules below still apply.

For the 26 December [local S5 build](research/S5Transfer/README.md), use its isolated Lean 4.34.1 stage and [offline commands](docs/REPRODUCIBILITY.md#offline-s5-build). The direction is tensor comparison → RH → zero displacement → order-one S5. Keep the `Expansion` premise on equation (10) visible. The inherited proof routes, dated receipts and manual admission records retain their own scopes.

The public source includes the [arithmetic frontier](research/RHRC/integration/opica_round4/arithmetic_frontier/README.md),
[Round 5 parity bridge](Zeta23/OPICARound5/ParityMomentBridge.lean) and
[Round 6 finite arithmetic](research/RHRC/integration/opica_round6/README.md).
Use the current checkout and its exact source policy for new work. The
[authority guide](research/RHRC/DOCUMENTATION_AUTHORITY.md) and
[reproduction recipes](docs/REPRODUCIBILITY.md) distinguish source inventory,
historical replay, fresh compiler evidence and full package acceptance.

The [2 November handover](research/RHRC/integration/opica_round4/progress/2026-11-02/HANDOVER.md),
[original Round 4 contract](research/RHRC/integration/opica_round4/INTEGRATION_HANDOVER.md)
and later handovers retain their dated scopes. Their old active-PR instructions
are historical. A new documentation or research change must name its exact
reviewed delta and evidence; it does not reopen an archived mathematical task
or authorize arbitrary parent changes.

The native follow-up remains a separate 100-root / 28-unit scope. Its
[continuation guide](research/RHRC/integration/opica_followup/continuation/2026-10-22/README.md)
and Stage 22 ledger distinguish historical source-bound roots from narrow local
gates; neither is a substitute for the original full-release acceptance.
Preserve historical renderer blocks and the instruction tail below exactly.

Keep the original Markdown/JSON contracts and both foundational PDFs unchanged.
Read their full statements and physical/domain requirements. Record necessary
implementation refinements explicitly; never silently narrow a required domain,
assume a desired conclusion in a packet, replace an actual construction with a
synthetic object, or introduce project axioms/placeholders. Preserve parent
mathematics, historical registries/configuration and all OPEN claims.

The Post-Green Amendment v1.1 is additional supporting research. Its four
proposals do not become mandatory roots without an explicit versioned promotion.
Preserve the C3 counterexample and the distinction between its unrestricted
false inequality and repaired supporting forms.

## Build discipline

- Keep Lean and Mathlib pinned by `lean-toolchain` and `lake-manifest.json`.
- Use a real compatible toolchain/cache; Linux objects cannot be reused by native
  Windows Lean. The source-only CORE delivery does not contain its advertised
  optional offline runtime or complete Git history.
- Do not run `lake update`, reset shared caches or change the pins to make a proof
  compile. An exported cache without package Git metadata needs explicit local
  package overrides, as described in the preserved delivery documentation.
- Assign a single owner to broad cache-writing builds. Independent narrow
  modules can use separate controlled output paths with real dependencies.
- Never count a stale inherited object as compilation of modified source.
- Use the continuation runner for all 28 continuation modules and independent
  consumers. It is a narrow gate, not a full-100 receipt.
- Record exact source hashes, compiler version, checkout/head/tree, command exit
  codes, logs, assumptions and transitive axioms. A successful process with a
  failed consumer or missing export is not a successful acceptance gate.
- Keep preparation, narrow/subset evidence and full-release readiness separate.
  Do not disable or relabel the full-release gate to publish an incomplete slice.

All continuation artifacts are individually listed and hash-bound in
`CONTINUATION_MANIFEST.json`. New work must update the explicit checkpoint
provenance/pin when changing those artifacts; this never grants proof authority
or permission to edit protected parent files.

The explicit DOC_NAV_2026_10_22_01 refinement covers seven named documentation
paths only. Verify their exact bytes through the manifest; it does not authorize
other parent changes. After changing ledger stages, run the continuation's
`refresh_navigation.py --write` and check its module table. Refresh the artifact
manifest after reviewed documentation changes and preserve renderer blocks.

## Green begins the next investigation

After every meaningful green result, inspect the actual proof and what it means.
Compiler and exact-source CI evidence determine formal validity. Harvest every
workflow/job and distinguish formal validity, regression, research output and
completeness. Read the actual scientific disposition, not merely a green wrapper.
Keep failed, blocked, pending, skipped and interrupted results explicit.

Compare with previous proofs, failed routes, handovers and open bottlenecks.
Trace assumptions upstream and consequences downstream; look for dependency
compression, compositions, equivalences, positivity/Gram structures, rigidity,
transform interpretations, limit arguments and restrictions on counterexamples.
Revisit old failures only when their failure reason has changed. Attack clues
with boundary cases, scaling, normalization, vacuity, circularity and analogous
systems where the desired conclusion fails.

Use PROVED, DERIVED, LEAD/HYPOTHESIS, EXPERIMENTAL SIGNAL and OPEN accurately.
End substantial green reviews with: what became formally true; workflow harvest;
what changed; upstream implications; downstream implications; resurrected routes;
new RH-relevant clues; falsification checks; highest-leverage next moves.

**RH, Step 4 and the independent closing inequalities remain OPEN.**
Supporting roots, infrastructure and numerical agreement do not close them.
