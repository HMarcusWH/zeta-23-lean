# Guide to the RH proofs

## Six checked endpoints

**Six checked Lean declarations reach Mathlib’s `RiemannHypothesis` without premises.** The [verification records](verification/README.md) document five endpoints checked by both Lean and Nanoda and one checked locally by Lean. They cover **two arithmetic lineages**. Several declarations use the same estimate or the same final argument.

Each theorem link opens the source at its checked revision. The first five names belong to `Zeta23.RHReference` and the last to `Zeta23.S5Transfer`. I, II and III retain their [original route labels](verification/native-three-proof/ROUTES.json).

| Route | Lean declaration | Checked revision | Evidence in 2026 |
| --- | --- | --- | --- |
| I · compact/Perron | [`riemannHypothesis_compact_literal_ramp_candidate`](https://github.com/HMarcusWH/zeta-23-lean/blob/75c200a9c90f96c5b67e468afd1d8a3afeda4188/Zeta23/RHReference/CompactEnergyAdapter.lean#L23) | `75c200a9` | [27 Nov · Lean and Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/45992350728) |
| Compact windows · spectral fallback | [`riemannHypothesis_compact_windows`](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/Zeta23/RHReference/CompactWindowAdapter.lean#L18) | `e8626e4f` | [29 Nov · Lean and Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257894687) |
| Compact windows · displacement fallback | [`riemannHypothesis_compact_displacement`](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/Zeta23/RHReference/CompactDisplacementAdapter.lean#L17) | `e8626e4f` | [29 Nov · Lean and Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257894687) |
| II · native spectral | [`riemannHypothesis_native_direct_windows`](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirectWindowAdapter.lean#L9) | `4af99494` | [1 Dec · Lean and Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) |
| III · native displacement | [`riemannHypothesis_native_direct_displacement`](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirectDisplacementAdapter.lean#L9) | `4af99494` | [1 Dec · Lean and Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) |
| Local tensor comparison | [`tensor_rh`](https://github.com/HMarcusWH/zeta-23-lean/blob/9b8e3bf5a7111ec0c03d9b7f2b3a90f2be694788/research/S5Transfer/S5Transfer/Tensor.lean#L41) | `9b8e3bf5` | [26 Dec · Lean](research/S5Transfer/verification/result.json) and [axioms](research/S5Transfer/verification/Check.txt) |

These checks apply to the staged sources at those revisions. A later checkout needs its own replay. The 1 December run recorded formal validation **PASS** and project admission **PENDING**. [Manual admission of RH, C1 and Step 4 remains open](docs/CURRENT_STATE.md#exact-mathematical-and-evidence-boundary).

## What the arguments share

The first five use [compact arithmetic credited to Levent Alpöge with Claude and Anthropic](Zeta23Arithmetic/PORT_NOTICE.md). **Route I** excludes zeros beyond one fixed line and uses Perron inversion to bound a weighted prime-power sum with its main term removed, called the [literal ramp](Zeta23/OPICARound6/PrimeDeficit/Source.lean#L66). The resulting energy bound gives C1, a bound on moment slices at arbitrarily large scales. The generated even and odd trials then rule out an off-line zero.

Four endpoints use a common [window estimate](Zeta23/RHReference/DirectWindowContract.lean#L21). For each $t>0$ there are arbitrarily large $Y$ for which the ramp is at most $x^{1/2+t}$ at **every** real $x$ in $[Y,Y^{3/2}]$. The rows show where the estimate comes from. The columns show how it yields RH.

| Source of the window estimate | [Spectral argument](Zeta23/RHReference/CofinalEnergyClosure.lean#L71) | [Displacement argument](Zeta23/RHReference/DirectDisplacementClosure.lean#L62) |
| --- | --- | --- |
| [Compact windows](Zeta23/RHReference/CompactWindowSource.lean) extend the fixed-strip and Perron argument to each tolerance. | Spectral fallback | Displacement fallback |
| [Native windows](Zeta23/RHReference/NativeDirect/WindowSupply.lean) transfer a weighted energy bound to the ramp. | II | III |

The spectral argument passes through C1 and the generated pair. The displacement argument bounds the [supremum of the distances](Zeta23/OPICATerminal/DisplacementCore.lean#L14) of nontrivial zeros from the critical line by every positive $t$. Hence it is zero. The [referee edition](papers/2026-12-04/master/README.md) presents II and III.

**The tensor comparison** uses [OpenAI’s tensor arithmetic](research/S5Transfer/README.md#provenance). At a sufficiently large scale with excess, an upper bound of $B$ would face a lower bound of at least $B+1$. Excluding such excess yields the critical line and then RH. [Zero displacement and order-one S5](research/S5Transfer/S5Transfer/Closed.lean) follow from RH. Feeding S5 back into RH would be circular. The separate [final-moment theorem](research/S5Transfer/S5Transfer/Check.lean) retains its `Expansion` premise.

## Reproduce the checks

Use a clean checkout of the indicated revision. The default root build covers only part of the repository.

| Endpoints | Procedure |
| --- | --- |
| I | Follow the [strict reproduction instructions](https://github.com/HMarcusWH/zeta-23-lean/blob/75c200a9c90f96c5b67e468afd1d8a3afeda4188/verification/opica-strict-step4/README.md#reproduction) and [Lean 4.35.0 workflow](https://github.com/HMarcusWH/zeta-23-lean/blob/75c200a9c90f96c5b67e468afd1d8a3afeda4188/.github/workflows/opica-strict-step4-review.yml). |
| Both compact fallbacks | Use the [compact-window instructions](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/verification/compact-window/README.md#reproduction-and-status) and both alternate checks in the [Lean 4.35.0 workflow](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/.github/workflows/compact-window-review.yml). |
| II and III | Follow the [Lean 4.35.0 qualification workflow](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/.github/workflows/native-three-proof-review.yml) for `windows` and `displacement` separately. |
| Tensor | Use the [offline Lean 4.34.1 build](https://github.com/HMarcusWH/zeta-23-lean/blob/9b8e3bf5a7111ec0c03d9b7f2b3a90f2be694788/research/S5Transfer/README.md#run-offline). Select `tensor` for RH or `full` to include S5. [Archived record verification](research/S5Transfer/README.md#verified-scope-on-26-december-2026) checks the stored evidence without recompiling. |

## Research variants

The [26 December source tree](https://github.com/HMarcusWH/zeta-23-lean/tree/978c13eba5d90393bda7071be921db06e11614d3) contains **23 further declarations** under `Zeta23/`, `Zeta23Arithmetic/` and `research/` with the same literal type and no written premises. Together with the six above, that gives **29 named declarations**. This count excludes conditional implications, equivalences, anonymous examples, verification wrappers and duplicate mirrors. The links below identify source statements. Each variant needs its own evidence to establish what was checked.

### Direct arithmetic and weighted energy

| Arithmetic input | Declarations |
| --- | --- |
| [Original TopG/VWin windows](Zeta23/RHReference/DirectWindowSource.lean) with the two closing arguments | [`riemannHypothesis_direct_arithmetic_windows`](Zeta23/RHReference/DirectWindowAdapter.lean#L17) · [`riemannHypothesis_direct_displacement`](Zeta23/RHReference/DirectDisplacementAdapter.lean#L15) |
| D3 · weighted energy directly bounds displacement | [`riemannHypothesis_native_weighted_displacement`](Zeta23/RHReference/NativeWeightedDisplacementAdapter.lean#L47) |
| [OPICA fixed-strip argument](verification/opica-native-terminal/README.md) through zero-error slices and C1 | [`riemannHypothesis_step4_native_arithmetic`](Zeta23/OPICANativeTerminal/Terminal.lean#L68) |

The [direct-window](verification/direct-arithmetic-window/README.md) and [direct-displacement](verification/direct-displacement/README.md) checks have separate scopes. The 1 December workflow selected only II and III. D3 was optional.

### Step 4 compression

The [implementation guide](verification/step4-pr333/PAPER_IMPLEMENTATION.md#assembled-routes) describes the shared arithmetic and the checks for individual components. S1 and S2 share a prime-error estimate. Several later constructions use the same local normalization or signed selector.

| Supplier or construction | Declarations |
| --- | --- |
| S1 · weighted prime counts, all exponents or a sequence tending to zero | [`riemannHypothesis_s1_countRich_independent`](Zeta23/Step4Compression/Weighted/S1/Terminal.lean#L9) · [`riemannHypothesis_s1_countRich_independent_null_sequence`](Zeta23/Step4Compression/Weighted/S1/Terminal.lean#L12) |
| S1 and S2 · cofinal and pointwise bounds at a selected prime | [`riemannHypothesis_s1_selected_prime_cofinal`](Zeta23/Step4Compression/Weighted/S1/Terminal.lean#L16) · [`riemannHypothesis_s2_selected_prime_pointwise`](Zeta23/Step4Compression/Weighted/S2/Terminal.lean#L8) |
| S3 · projected coverage | [`riemannHypothesis_s3_projected_coverage_direct`](Zeta23Arithmetic/Research/Step4Compression/S3/Terminal.lean#L10) · [`riemannHypothesis_s3_projected_coverage`](Zeta23Arithmetic/Research/Step4Compression/S3/Terminal.lean#L19) · [`riemannHypothesis_s3_projected_coverage_isotypic`](Zeta23Arithmetic/Research/Step4Compression/S3/Terminal.lean#L26) |
| S4 · defect cost and discounted completion | [`riemannHypothesis_s4_defect_price`](Zeta23Arithmetic/Research/Step4Compression/S4/Terminal.lean#L7) · [`riemannHypothesis_s4_discounted_whole_source`](Zeta23Arithmetic/Research/Step4Compression/S4/WholeSourceTerminal.lean#L51) |
| S4.Q · quotient completion | [`riemannHypothesis_s4_quotient_completion`](Zeta23Arithmetic/Research/Step4Compression/S4Q/Terminal.lean#L10) |
| S34 · joint compression | [`riemannHypothesis_s34_joint_compression`](Zeta23Arithmetic/Research/Step4Compression/S34/Terminal.lean#L7) · [`riemannHypothesis_s34_joint_compression_defect`](Zeta23Arithmetic/Research/Step4Compression/S34/Terminal.lean#L10) |
| S34+ · covolume bounds on selected families | [`riemannHypothesis_s34plus_joint_covolume_hybrid`](Zeta23Arithmetic/Research/Step4Compression/S34Plus/Terminal.lean#L29) · [`riemannHypothesis_s34plus_joint_covolume_aggregate`](Zeta23Arithmetic/Research/Step4Compression/S34Plus/Terminal.lean#L35) · [`riemannHypothesis_s34plus_selected_endpoint`](Zeta23Arithmetic/Research/Step4Compression/S34Plus/SelectedEndpointTerminal.lean#L13) |
| S34+.S · balanced windows with two selectors | [`riemannHypothesis_via_balanced_supplier`](Zeta23Arithmetic/Research/Step4Compression/S34Slack/Terminal.lean#L9) · [`riemannHypothesis_via_balanced_supplier_balanced_retained`](Zeta23Arithmetic/Research/Step4Compression/S34Slack/Terminal.lean#L12) |
| S34+.S · relaxed powers with the same selectors | [`riemannHypothesis_via_balanced_supplier_power`](Zeta23Arithmetic/Research/Step4Compression/S34Slack/Terminal.lean#L16) · [`riemannHypothesis_via_balanced_supplier_power_retained`](Zeta23Arithmetic/Research/Step4Compression/S34Slack/Terminal.lean#L19) |
