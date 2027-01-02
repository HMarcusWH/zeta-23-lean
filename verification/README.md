# Verification evidence by proof route

## Seven checked endpoints

The [proof catalog](../PROOFS.md#seven-checked-endpoints) groups seven RH conclusions without premises by route. The combined archive covers all seven at one revision. To check a new revision, [run all seven on main](../docs/REPRODUCIBILITY.md#all-seven-on-main). The combined summary requires twelve proof jobs and checks each receipt against the event commit and tree.

| Selection | Source | Evidence |
| --- | --- | --- |
| All seven endpoints | [`f2df1d93`](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81) | [Run 52383057227](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52383057227) · [Guide](rh-six/README.md#seven-route-evidence) · [Index](rh-six/archive/52383057227/index.json) |
| Native Step 4 and `throughGeneratedPair` | [`2a251714`](https://github.com/HMarcusWH/zeta-23-lean/tree/2a25171452c064798e05125f9ade28bcef574baf) | [Ordered job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52055154725/job/160955133397) · [Both archives](native-tensor-step4/README.md) · [Index](native-tensor-step4/archive/index.json) |
| Five Alpöge–Claude endpoints and `tensor_rh` | [`c60de92b`](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad) | [Six-route run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046) · [Guide](rh-six/README.md) · [Index](rh-six/archive/51996539046/index.json) |

The native job checked seven statements in one export, including one RH endpoint. Its [S5 compilation](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52045763127) supplies a separate baseline. All four archived ZIPs retain their original bytes.

## Six checked endpoints

**All six endpoints passed Lean and Nanoda** in [run 51996539046](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046) on 27 December 2026. The [proof guide](../PROOFS.md#six-checked-endpoints) links each declaration and its job logs. Use the [archived index](rh-six/archive/51996539046/index.json) to trace a result to the original source [`c60de92b`](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad) and the [summary ZIP](rh-six/archive/51996539046/summary.zip) for the eleven job archives.

| Endpoints | Verification at `c60de92b` |
| --- | --- |
| Five compact and native routes | Each route had two builds on Lean 4.35.0. One ran `leanchecker --fresh`. The other compared the exported proof against Mathlib using Nanoda and Lean. The compiled endpoint hashes matched in all five pairs. |
| [Tensor comparison](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673854) | One job built the theorem with Lean 4.34.1. The Lean 4.36.0 comparator recorded acceptance by Nanoda, Lean default and Lean paranoid. |

Every endpoint has the exact type `RiemannHypothesis` and uses only `propext`, `Classical.choice` and `Quot.sound`. The [six-route guide](rh-six/README.md) explains how to verify the archive offline and run fresh checks on `main`. Formal validation passed. Manual project admission remains pending.

## Earlier checks

The results below identify the earlier revisions used in the papers and local S5 build. Each historical receipt applies to its own sources and checker versions.

| Endpoint and checked source | Historical evidence | Fresh reproduction |
| --- | --- | --- |
| I · [Compact/Perron](https://github.com/HMarcusWH/zeta-23-lean/blob/75c200a9c90f96c5b67e468afd1d8a3afeda4188/Zeta23/RHReference/CompactEnergyAdapter.lean) · `75c200a9` | [27 November](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/45992350728) · All nine jobs passed, including independent stock replay, Nanoda and the review packet. | [Route I](../docs/REPRODUCIBILITY.md#route-i) |
| [Compact-window spectral fallback](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/Zeta23/RHReference/CompactWindowAdapter.lean) · `e8626e4f` | [29 November](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257894687) · The common and independent builds and the windows Nanoda job passed. | [Compact windows](../docs/REPRODUCIBILITY.md#compact-window-fallbacks) |
| [Compact-window displacement fallback](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/Zeta23/RHReference/CompactDisplacementAdapter.lean) · `e8626e4f` | [29 November](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257894687) · The displacement Nanoda job passed in the same six-job run. | [Compact windows](../docs/REPRODUCIBILITY.md#compact-window-fallbacks) |
| II · [Native spectral](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirectWindowAdapter.lean) · `4af99494` | [1 December](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) · The `windows` jobs passed, including Nanoda. | [Route II](../docs/REPRODUCIBILITY.md#routes-ii-and-iii) |
| III · [Native displacement](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirectDisplacementAdapter.lean) · `4af99494` | [1 December](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) · The `displacement` jobs passed, including Nanoda. | [Route III](../docs/REPRODUCIBILITY.md#routes-ii-and-iii) |
| [Tensor RH](https://github.com/HMarcusWH/zeta-23-lean/blob/9b8e3bf5a7111ec0c03d9b7f2b3a90f2be694788/research/S5Transfer/S5Transfer/Tensor.lean) · `9b8e3bf5` | [26 December](../research/S5Transfer/verification/result.json) · Lean 4.34.1 checked `tensor_rh`. The [consumer](../research/S5Transfer/verification/Check.txt) reports the three standard axioms. The [later tensor job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673854) adds Nanoda at `c60de92b`. | [Tensor RH only](../docs/REPRODUCIBILITY.md#tensor-rh-only) |

Routes II and III share their arithmetic window supplier. The two November fallbacks instead construct windows from route I’s fixed-strip/Perron estimate. At `4af99494` the [qualification workflow](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/.github/workflows/native-three-proof-review.yml) reconstructed a Lean 4.35.0 stage for each native route. Source, common build, independent build, alternate checker and aggregate all passed for each. The two aggregates recorded **formal validation PASS** and **project admission PENDING**. The separate [compiler diagnostics](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/.github/workflows/native-three-proof-frontier.yml) check selected module groups.

The [December referee edition](../papers/2026-12-04/master/README.md) uses II and III. It is dated 4 December 2026 and [merged on 5 December](https://github.com/HMarcusWH/zeta-23-lean/pull/338). See the [manuscript-to-Lean correspondence](../papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) and [current state](../docs/CURRENT_STATE.md). The historical runs establish what passed at the specified revisions. A fresh build generates new evidence. Manual admission of RH, C1 and Step 4 remains open.

## S5 consequences

The [new native proof](native-tensor-step4/README.md) supplies S5 and C1 before RH. The [earlier full tensor build](../docs/REPRODUCIBILITY.md#full-s5-build) starts from RH to obtain zero displacement, `S5Abs 1`, `S5Contract 1 0` and both existential suppliers. These are consequences of the sixth endpoint. The separate last-moment result has type `Expansion → Equation10`. [Checking the archive](../research/S5Transfer/README.md#verified-scope-on-26-december-2026) validates the saved compiler records without invoking Lean.

## Research variants

The [independent prime-ramp and repaired prefix proposals](../docs/PROJECT_GUIDE.md#independent-native-step-4) are open research. Their finite comparisons are separate from kernel receipts.

Use the [research inventory](../PROOFS.md#research-variants) to identify other compositions and their shared arithmetic. The [29 November proof job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257953464) at [`b4e8e58f`](https://github.com/HMarcusWH/zeta-23-lean/tree/b4e8e58f41fcd8fc9c1df1c9ad6c1a16fc37ffe2) passed for the [generalized statements in Papers XXXIV and XXXV](../docs/master-paper-generalizations.md).

The optional weighted benchmark D3 has its own entry in the [route inventory](native-three-proof/ROUTES.json). The 1 December terminal run selected only `windows` and `displacement`. The 27 December six-route run also excluded D3. The original TopG/VWin [arithmetic-window](direct-arithmetic-window/README.md) and [displacement](direct-displacement/README.md) profiles also require their own full acceptance receipts. The earlier [direct-slice R8 attempt](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46075655463) ended in failure on 28 November.

The [strict route I procedure](https://github.com/HMarcusWH/zeta-23-lean/blob/75c200a9c90f96c5b67e468afd1d8a3afeda4188/verification/opica-strict-step4/README.md) and [compact fallback procedure](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/verification/compact-window/README.md) are pinned to their respective checks. Those documents specify what their checkers require. The dated runs above record which checks actually finished.
