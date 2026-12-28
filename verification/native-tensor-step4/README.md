# Native Step 4 verification

On 27 December 2026 Lean default, Lean paranoid and Nanoda accepted the [ordered proof](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/Finish.lean). It supplies S5 and C1 without a prior RH result. The [generated-pair consumer](../../Zeta23/RHReference/Step123MomentHandoff.lean) uses C1 to give `Zeta23.NativeTensor.throughGeneratedPair : _root_.RiemannHypothesis`. This is the seventh [checked endpoint](../../PROOFS.md#seven-checked-endpoints). The [earlier six](../rh-six/README.md) have their own run and toolchain records.

## Original artifacts

The [machine-readable index](archive/index.json) gives the full source commits, trees, SHA-256 digests, export hashes, module counts and exact statements. Each ZIP preserves the original GitHub artifact bytes.

| Job | Source | Record | What ran |
| --- | --- | --- | --- |
| [S5 first](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52045763127/job/160924847238) | [`f4b50fea`](https://github.com/HMarcusWH/zeta-23-lean/tree/f4b50feade4d6d2415eb3f64bdb1b5c0aaeac3f6) | [s5-clean.zip](archive/52045763127/s5-clean.zip) · [17952795013](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52045763127/artifacts/17952795013) | Lean 4.34.1 compiled 1,391 modules with zero cache hits and reported the axioms. |
| [S5, C1, generated pair](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52055154725/job/160955133397) | [`2a251714`](https://github.com/HMarcusWH/zeta-23-lean/tree/2a25171452c064798e05125f9ade28bcef574baf) | [ordered-verification.zip](archive/52055154725/ordered-verification.zip) · [17955262728](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52055154725/artifacts/17955262728) | The runner checked 1,705 staged inputs, reused 1,700 inherited records, recompiled the five new modules and audited all three roots. The comparator checked the complete solution export. |

All 1,391 S5 object hashes match across the two runs. The ordered run used Lean 4.34.1 and Mathlib `d13f23b7` for the proof, with a separate Lean 4.36.0 judge. The seven exported statements comprise four S5 results, two C1 results and one RH conclusion. Each reports exactly `propext`, `Classical.choice` and `Quot.sound`. The control suite accepted the clean probe and rejected a different statement, an extra axiom and a tampered proof.

## What the proof uses

An imported module can supply many declarations or none. The [Lean audit](../../research/NativeTensorStep4/audit/Audit.lean) traverses the proof and type dependencies. The last column includes library declarations.

| Root in `Zeta23.NativeTensor` | Imported project modules including root | Project modules reached | Declarations reached |
| --- | ---: | ---: | ---: |
| [`orderOne`](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/S5.lean) | 1,391 | 1,103 | 134,729 |
| [`nativeC1`](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/C1.lean) | 1,648 | 1,108 | 133,097 |
| [`throughGeneratedPair`](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/Finish.lean) | 1,649 | 1,360 | 138,433 |

The roots share 21,497 declarations from 945 OAI modules. Both suppliers use the strict selector, [witness construction](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/Witness.lean) and [comparison](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/Compare.lean). Neither reaches the other, the earlier tensor endpoint or an unconditional zero-displacement result. Only the final root reaches the stock RH declaration. The parity comparison proves both cases of its split on zero displacement.

## Source provenance

The [original fork inventory](../../UPSTREAM_BASELINE.json) gives the Git baseline. Match the module origins in each `build/audit/*.jsonl` trace to the corresponding Lean paths at that baseline. Compare the repository blobs before any staged compatibility edits.

| Root | `OAI` modules | `Zeta23` modules | `NativeTensor` modules | Fork paths within `Zeta23` | Identical Git blobs |
| --- | ---: | ---: | ---: | ---: | ---: |
| `orderOne` | 945 | 155 | 3 | 43 | 41 |
| `nativeC1` | 945 | 160 | 3 | 43 | 41 |
| `throughGeneratedPair` | 945 | 411 | 4 | 46 | 44 |

The last two columns are subsets of the `Zeta23` column. Of the 46 terminal paths, `Zeta23/Poisson/PaperFT.lean` and `Zeta23/ZetaReflect.lean` have changed since the fork. The terminal adds three `XiPrime` paths over C1. This counts reachable source paths, without assigning authorship to every declaration. The [independent route](../../docs/PROJECT_GUIDE.md#independence-checks) must address both the arithmetic input and inherited analytic proofs.

## Verify the saved evidence

From the repository root with Python 3.12, run

```sh
python3 -I -B verification/native-tensor-step4/verify_archive.py
python3 -I -B verification/native-tensor-step4/test_archive.py
python3 -I -B research/NativeTensorStep4/test_build.py
```

The [reader](verify_archive.py) pins both artifact hashes and rebuilds the index from the module logs, audit inventories and kernel records. It compares all staged proof sources with the checkout. Expect three `PASS` lines. The [PR check](../../.github/workflows/native-tensor-receipts.yml) also runs the negative controls with Python optimization.

Inside the ordered ZIP, inspect `build/modules.jsonl`, the three `build/*-compiled.json` reports and `build/audit/*.jsonl`. See `checks/receipt.json` for the statements, `checks/controls.json` for rejection results and `checks/native-comparator.log` for the three acceptances. The separate challenge and invalid control fixtures are isolated from the proof sources.

For a [fresh run of all seven](../../docs/REPRODUCIBILITY.md#all-seven-on-main), use the combined workflow. For **native Step 4 alone**, dispatch [Native tensor Step 4](../../.github/workflows/native-tensor-step4.yml) on the desired revision. Manual runs start clean. The archives contain digests and logs. A fresh run regenerates the compiled objects and kernel exports. The [build guide](../../research/NativeTensorStep4/README.md#reproduction) also supports stopping after an individual stage.

The result applies to this source port and arithmetic lineage. Manual admission of RH, C1 and Step 4 remains open. The original printed theta-band reconstruction and the separate `Expansion → Equation10` implication retain their own scopes.
