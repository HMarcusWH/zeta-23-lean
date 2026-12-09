# S4 / S34+ integration handback — 9 December 2026

## Result and source identity

The four source collisions are resolved in one successor. All **100 distinct input paths** are retained in the active tree, representing **104 original postimages**: 55 from S4 and 49 from S34+. Of those 100 active paths, 99 match one original input blob exactly; `M48ServedClearance.lean` is the composed postimage. Both versions of every collision remain available in the evidence archive and at their immutable review commits.

The integration preserves all nine canonical S4 generic results, all three S34+ generic interfaces, the complete S4 multifold-twist repairs, S4's selected-prefix binder and direct S4.04 body, all eight S34+ completion/budget/aggregate support roots, original fixtures, controls, historical receipts, attribution and workflow guards. The three S34+ generic interfaces now live in `ValuationQuotientPivotsCompatibility.lean`.

**This is a completed source consolidation with bounded qualification.** Full arithmetic qualification remains blocked. No original unit, independent supplier or global claim is promoted: **RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN**.

| Identity | Exact reference |
|---|---|
| Repository | `HMarcusWH/zeta-23-lean` |
| Common assignment baseline | `35de178dbbca5700ec884f368ec7849075a296fe`, tree `d5de256b4896caeb40e51479943992fd6701e4c7` |
| S4 immutable input | `96c39f44c2f1d47597b4b5fabca9bf1590cc864f`, tree `c1004185e90f39fbe90b3f6c0763f1bd8c315e56` |
| S34+ immutable input | `5c2bedcac9f6da8b2fe895edd69c863be80a855d`, tree `6a05ab0a2c34021655a917ef0c634f91b4f32680` |
| Independent fixture freeze | `a34e241d6c112e60249bf2a000e8fd3169d020b4`, tree `874c5c4119ffef4f5a57dd2f3b1454f050eeaedb` |
| Compiled production source | [124c35bc0fe188a2e9070c111357b44d4f373660](https://github.com/HMarcusWH/zeta-23-lean/commit/124c35bc0fe188a2e9070c111357b44d4f373660), tree `becd21806549aa36b0dbe9dd3287608613795ff1` |
| Isolated successor branch | [work/s4-s34plus-integration-20261209](https://github.com/HMarcusWH/zeta-23-lean/tree/work/s4-s34plus-integration-20261209) |

The production commit retains both review histories, through the fixture-freeze first parent and original S34+ second parent. The final child commit adds the handback and verification inventories without changing the compiled Lean sources. PR333, main and the shared arithmetic branch were not updated.

The authenticated production comparisons contain 105 paths against the common baseline (100 added, five modified), 51 against S4 (50 added, one modified), and 60 against S34+ (54 added, six modified). The final documentation delta is listed separately in the delivery manifest. The existing `research/s4-s34plus-consolidated-20261209` branch was checked and still pointed exactly to original S4; it supplied no earlier consolidation.

## Collision decisions

| Collision file | S4 blob | S34+ blob | Successor blob | Decision |
|---|---|---|---|---|
| `ValuationQuotientPivots.lean` | `0908bc8e74b5f871ea40964d25e1d0d8d8d1ddd8` | `6c29a006068cd2e38242b7ee3a28f2dbc7a8ccd5` | `0908bc8e74b5f871ea40964d25e1d0d8d8d1ddd8` | Canonical S4 plus separate compatibility module |
| `M48HybridNormalization.lean` | `8411be2f325e4d66eb58cca85a29821786c5639c` | `bc4963b9fe216d19e2a28727976badec0c519231` | `8411be2f325e4d66eb58cca85a29821786c5639c` | S4 full column/seesaw repair |
| `M48ServedClearance.lean` | `0ca8beca8906c59119a71a272ab2214388ab6e9b` | `78facbdda72c0ac3867b234a011e15e8290c5232` | `d7f09d8f7c26cbf4ddc4f3185481b585e6e27313` | Composed quotient-aware actual adapter and log-price control |
| `M48UnmarkedScale.lean` | `0740d897942dc1daa08622b2e962ef979947cfba` | `03f9ed9e9c4378e15ede578d48e63e27e1dfd6ed` | `0740d897942dc1daa08622b2e962ef979947cfba` | S4 full typing and underlying-twist repair |


The canonical quotient and determinant-price files retain their complete original bytes. In particular, arbitrary pivot-block recombination remains available: a block matrix with blocks `B, 0, -C, I` acts on the entire original family and has determinant `det B`. Neither an invertibility assumption on B nor a nonempty or independent original family is introduced. Determinant prices retain `E * log p`, or the supplied actual norm price for a general valuation.

The compatibility module retains the weaker ring-only extraction theorem and a separate theorem proving field independence of any supplied irredundant subfamily. Its third theorem only reorders the canonical conjunction. All three public headers match original S34+ and passed literal independent type and binder comparisons. Standalone callers using these historical names should import `ValuationQuotientPivotsCompatibility`; M48 already imports it.

The served-prime adapter calls canonical `exists_quotient_pivot_matrix` and unpacks `⟨J, hJ, hli, _hirredundant, mat⟩`. Its target submodule is still `(integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)`. It preserves every original `Fin n` row, the tested minimum exponent, all primes/places and allowed `MFoldTwist`s, coprimality, the fixed rational scale, and the downstream rank bound. S4's `toTwist` use remains confined to the underlying column gauge/seesaw inputs. The logarithmic served-prime negative control is retained verbatim from S34+.

## Qualification and observed failures

The local compiler is Lean **4.35.0**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, executable SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`. Mathlib source is `56a005855ea17e0b0958f73ec801ae140b0a1679`; its manifest SHA-256 is `6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147`.

| Check | Result and scope |
|---|---|
| Canonical S4 generic modules; new compatibility module; integration consumer | PASS from fresh owned project outputs |
| Literal expected types and rigid universe/binder signatures | PASS: nine canonical + three compatibility comparisons |
| Axioms and four-channel closure | PASS: 15 roots; only permitted axioms; no unresolved edge or arithmetic-project origin |
| Separate compilation and closure repeat | PASS: all seven compiled modules and 12 exact comparisons; identical closure graph |
| Fresh kernel: generic consumer | PASS, exit 0, 517.032 seconds |
| Fresh kernel: compatibility module | PASS, exit 0, 439.749 seconds |
| S4 finite rational controls | PASS: 152 exact assertions / 28 fixtures; historical output checksum reproduced |
| Served-prime integer metadata controls | PASS: six checks in normal and optimized Python |
| S34+ lattice controls | PASS: 2,423 exact checks plus one separately classified numeric control |
| Selected-prefix scalar controls | PASS: 19,440 exact rational cases in each Python mode |
| Selected-index Python source controls | PASS: six fixture mutations and output-reuse rejection in each mode; six Lean negative types remain blocked |
| Exact candidate assembly controls | PASS: 6/6 normal and 6/6 optimized at source commit 124c35bc0 |
| Authentic baseline policy unit controls | PASS: 17/17 normal and 17/17 optimized; this is not successor seal acceptance |
| Resolved source inventory | PASS in normal/optimized Python: all 100 original paths, 104 original postimages and 28 units retained |
| Checker positive/negative controls | PASS: intended wrong-type, binder, axiom, origin, unresolved-edge and missing-channel rejections |
| Changed M48 arithmetic bodies, S4.04 and selected-index Lean consumers | BLOCKED_BEFORE_TARGET by missing arithmetic prerequisite objects |
| Alternate kernel | NOT_RUN: authenticated sandbox preflight failed |
| Whole arithmetic qualification / S34P.09 cost / original-unit admission | Not established; no promotion |


The generic dependency closure contains **15 roots**: three pre-existing pivot roots, nine canonical S4 roots and three preserved S34+ roots. Its union has **15,922 declarations**, with **133,749 type**, **223,935 value**, **2,648 structural**, and **94,909 instance** dependency edges. No unresolved edge, forbidden axiom or `Zeta23Arithmetic` origin was accepted. Allowed axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`. Graph SHA-256: `f536081f21106bf9fceb75a6822d8422c384d6cd30a6ad64aae002fa7048b572`. The theorem inventory records individual expected constants, source modules, compiled proof-artifact hashes and root closure counts.

Fresh project compilation uses owned output directories with no inherited project objects on `LEAN_PATH`. Package source revisions and the manifest were checked, but no independent artifact manifest authenticates the inherited Mathlib/runtime objects. The separate repeat reproduced all seven compilations and all 12 exact comparisons. The three canonical objects are byte-identical across repeats. Four fixture/compatibility/consumer objects differ only in one embedded absolute source-directory string; the receipt records both raw hashes and this explicitly limited normalization. Historical S4 object hashes differ from the new outputs and remain historical evidence. The repeated dependency graph is byte-identical. Cache paths were treated as read-only by the processes; this is not a filesystem isolation claim. The receipts therefore describe their local stage and do not establish an independently reconstructed whole arithmetic environment.

Three failures or blockers require explicit separation:

1. **Historical S4 hosted failure.** [Run 48342247495](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48342247495), attempt 1, [job 148442512936](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48342247495/job/148442512936), failed at `GenericSupportChecks.lean:110:25`: the field expression `(Real.exp_pos _).not_le` was invalid. The integration-only checker uses `not_le_of_gt (Real.exp_pos _) h`; the original checker is preserved. Artifact 16314991369 is 9,513 bytes, SHA-256 `875ae155bbc064fa3f6b67272effb935cd56223b4c579eefac98546546480365`. Its input and log hashes were verified. Its overall failed gate is not treated as a historical pass.
2. **Supplementary fixture import omission.** The new nine-root expected file omitted the import defining `NormedField`. Its frozen bytes remain unchanged. A separate elaboration wrapper prepends only `import Mathlib.Analysis.Normed.Field.Basic`, then includes the exact frozen bytes. The wrapper's SHA-256 is `91dc313847c4ee4fa8e12b301207803360f7f149eb5c224243ebdf5d5e485dec`. Both the original failure and corrected-environment checks are preserved. The three-interface compatibility fixture required no correction and was frozen before its candidate proofs.
3. **Actual arithmetic prerequisite block.** A bounded retry built the exact pinned `Mathlib.Data.Complex.Basic` alias and baseline `M48TaggedBasisData`. `M48ShortWitnessData` then failed at import because `Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions.olean` was absent. The changed M48 theorem bodies were not reached. The actual interface checks, identity-only negative control, S4.04 exact consumer, selected-index expected comparison and six Lean negative types remain blocked before their intended checks. The S4.04 expected fixture separately stopped at absent `M49TaggedReceiptData.olean`. Their import failures are not counted as successful negative tests. The baseline import walk spans 388 project modules; no broad arithmetic reconstruction was attempted.

The alternate checker preflight failed with `bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted`, exit 1. Its sandbox policy was not changed; candidate alternate-kernel checking was not run. Historical branch-specific workflows and their guards remain intact. No new hosted generic workflow was dispatched for this successor; local evidence is explicitly labelled.

## Original obligations, fixtures and cross-lane compatibility

The original denominator remains **11 S4 + 17 S34+ = 28 units**. `ORIGINAL_28_UNIT_LEDGER.json` preserves every frozen registry record, original role and expected-type mapping, historical disposition, and actual source registration. All 28 have `PRESERVED_NO_UNIT_ADMISSION` in this integration. The full and narrow conditional consumers for S4.C and S34+.AGG.C are separately recorded, including the registry/planned-root naming drift. The new generic APIs and eight selected-prefix additions do not enlarge or discharge that denominator.

### S4 — 11 units

| Original unit | Retained disposition; no admission in this integration |
|---|---|
| `S4.01` | Conditional multiplication of forward and reciprocal heights for the identical nonzero volume family. It constructs no completion. |
| `S4.02` | Generic scalar consequence of `n+k=d`, the height lower bound and short upper bound; no division. |
| `S4.03` | Positive-rank cancellation using both the scalar inequality and budget. |
| `S4.04` | Conditional same-tag source join from `r : M49TaggedReceipt D`; now direct full-Gram with original quarter price. No independent receipt supply is constructed. |
| `S4.05` | Projects .06's exact `n,k,y,V,δ,K,J`. Existing source uses the hybrid supply. |
| `S4.06` | Obtains one hybrid tagged receipt for each `P,D`; .04 proves height and budget on that same witness. |
| `S4.07` | Uses `defect_supplier_of_full_receipts` and `star_of_defect_receipt`, hence .01–.03. No direct old-star invocation; retained arithmetic arrives through .06. |
| `S4.08` | Uses `parameter_upper_of_star`, `m51_signed_selector_candidate`, and new star for every rebased datum. |
| `S4.09` | Exact parameter-to-principal-upper adapter applied to .08. |
| `I333.S4.C` | Registered full conditional consumer from `FullDefectSupplier`; converts to the narrow consumer. That conditional path retains `EndgameReceivers.retained_selector`. |
| `I333.S4.T` | Existing composition through .09, hybrid normalization, and M51. |

### S34+ — 17 units

| Original unit | Retained disposition; no admission in this integration |
|---|---|
| `S34P.01` | Generic independent-family positive finrank; not actual Data row positivity. |
| `S34P.02::aggregate-2L` | Scalar paired-covolume cancellation with aggregate coefficient 2L. |
| `S34P.02::old-long-3L` | Separate scalar cancellation using the original 3L long inequality. |
| `S34P.03` | Same-family receipt is projected from shared_targets_via_m48_hybrid; source join has no frozen Lean target definition. |
| `S34P.04` | Registered strict root absent. Hybrid alternative short_family_covolume_via_hybrid and conditional normalization/selected-index receivers exist. |
| `S34P.05::exact-long` | Arbitrary-prefix long_forms_five_halves_via_trace gives coefficient 5/2, then exact target coefficient 3. Empty row space is handled separately. |
| `S34P.05::selected-quotient` | Projects joint_covolume_receipt_exact. New selected-prefix common completion remains conditional on actual IndexLe for that selected family. |
| `S34P.06` | Existing body uses hybrid receipts. New joint_aggregate_supply_of_selected_index proves a candidate implication M48SelectedIndexSupply -> literal FullAggregateSupplier; hypothesis remains open. |
| `S34P.07` | Positive-rank division consumes the actual aggregate budget. |
| `S34P.08::exact` | Strict registered root absent. Hybrid alternative and of_short receiver exist; selected-index receiver is conditional. |
| `S34P.08::aggregate` | Uses the existing hybrid joint_aggregate_supply and M51 rebase. |
| `S34P.09` | No net dependency/cost reduction is claimed; fresh four-channel closure costs still required. |
| `I333.S34PLUS.EXACT.C` | Exact short/long/row-positivity supplier implies stock RH. |
| `I333.S34PLUS.AGG.C` | Aggregate supplier implies stock RH. |
| `I333.S34PLUS.T::exact` | Registered strict terminal absent. Hybrid terminal is alternative; normalization and selected-index conditional terminals are distinct extension roots. |
| `I333.S34PLUS.T::aggregate` | Aggregate terminal inherits the existing hybrid supplier. |
| `I333.S34PLUS.ROWPOS` | Actual positive row dimension comes from D.m47_actual_positive_row_candidate; independent from generic S34P.01. |


All original expected-type fixtures remain unchanged. The four original freeze references and blob/hash identities are recorded in `inventory/original-fixture-identities.json`; S4 completion and S34+ selected-index fixtures retain their own source histories. The new compatibility fixture is Git blob `df52ab4e59b3ac67d89d2c1d3049644bd038d4fe`, SHA-256 `bde6271793971dd7ef752ac418f9647ad63361f3fced089207fe16554562e072`, frozen in `a34e241d…` before implementation. The supplementary canonical expectations are additional comparison evidence, not replacements for original fixture authority.

The independent source review checked all 13 shared M48 headers, S4.04's unchanged public header, all eight S34+ completion/budget/aggregate roots, S4.Q's indexed receipt at `76711b31…`, and S34's common-witness source at `5bc3b430…`. Each selected-family conclusion retains the same `w.y`, its supplied δ, one actual completion, the quadratic near-span condition and a single `2δ` charge. The implication `M48SelectedIndexSupply → FullAggregateSupplier` remains conditional. S4.Q retains externally indexed period and fit; S34+'s existing type fixes the common period but does not state a common θ across every prefix. Retain the indexed receipt when those external equalities matter.

S4.04 directly constructs its full-Gram receipt with `m49_full_covolume`, `m49_price_quarter` and the row-positive reciprocal-height input from the same tagged completion. Its quarter price `K=b³/4` and `J=0` remain intact. It requires the stronger tagged receipt; the selected quadratic near-span condition alone does not provide it. No full arithmetic closure-cost comparison was executed, so S34P.09 remains unmeasured. Alpöge / Claude / Anthropic attribution and upstream `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` provenance remain visible.

## Remaining mathematics and central integration recipe

The generic improvement is precise: remove quotient-redundant rows before pricing pivots, retain arbitrary clearing matrices within the pivot block, and lift them to every original row without changing their determinant. Finite rational examples confirm the expected distinctions, including empty/dependent/repeated rows and nondiagonal savings. They do not measure actual automorphic denominators or construct a Smith basis for the arithmetic module.

The **universal independent normalization** still needs the required common positive q and short set before every finite family, with the original all-prime/all-place/all-multifold-twist index contract. The retained hybrid construction continues to use its attributed marked and level inputs.

The separate **selected-family supplier** still needs, for every `P,D`, one actual `w : M48SelectedPrefix D` and δ satisfying

```lean
δ ≤ 5 * D.rowDim * log (1+D.b^2) * D.budget ∧ D.IndexLe w.y δ
```

An adequate local route must measure matrices on that same `w.y` at all exceptional served places and allowed twists, with logarithmic determinant costs obeying

```text
|w.t| * dim(Column) * (allowedLoss(N) * log N)
  + sum_{p in exceptionalPlaces \ {N}} price(p)
≤ 5 * rowDim * log(1+b²) * budget.
```

The level charge is paid once. Actual B051/B052 depth, projector and physical-map transfer, and an affordable source-specific determinant bound remain missing. The served negative control only shows overpayment by the coarse uniform formula; it does not lower-bound the optimum index of the actual selected rows.

Central integration can review the unified baseline patch and apply it once to a fresh branch at its current PR333 head. At the recorded readback, PR333 head `95a2823664d175d2fb302787270ab95ae48693bc` had six paths disjoint from the 100-path integration denominator. Recheck that comparison if the head has moved.

```bash
git switch -c review/s4-s34plus-integration <current-pr333-head>
git apply --check S4_S34plus_integration_2026-12-09.patch
git apply --index S4_S34plus_integration_2026-12-09.patch
python3 -B verification/s4-s34plus-integration/check_source.py
python3 -O -B verification/s4-s34plus-integration/check_source.py
```

The assigned environment/qualification owner must provide the pinned arithmetic dependency stage and rerun UnmarkedScale, HybridNormalization, ServedClearance, SelectedPrefix and their exact consumers. A compatibility failure discovered there belongs to the S4/S34+ integration owner; mathematical affordability remains with its supplier owners. Central integration retains responsibility for composed source seals, complete routing, current-head full gates and any later admission. The separate S34 scalar repair remains its own reviewed change. This handback makes no background-work promise and performs no PR333/main merge.

The delivery includes the Markdown handback, unified patch, source/evidence manifest and evidence archive. The archive contains all original postimages, independent review, raw logs, source and fixture hashes, commands and exit codes, exact consumers, closure export, repeat results, failed diagnostics and bounded environment probes. Reproduction requires the stated Lean/Mathlib environment; the archive is not an offline dependency runtime.
