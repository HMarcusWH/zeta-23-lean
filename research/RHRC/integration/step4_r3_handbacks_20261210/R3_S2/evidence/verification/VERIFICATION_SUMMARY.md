# R3 S2 verification summary

**No S2 target theorem reached successful elaboration. All ten existing Round 2 candidates remain unqualified, and both new Round 3 actual candidates remain uncompiled.** The current blocker is the execution environment and missing dependency objects, not a demonstrated mathematical rejection.

## 1. Source context and authority

The assigned source is `9f62bf89b4e86adcdfea155c2322859bed000bdd`, tree `5065d9c3573765299fa37fc03ae72edc8f6b9a4d`. Existing R2 S2 source and fixture bytes are unchanged. The local new-source commit is `8c1feda21c91d5d16cb69a89224db659be16edc9`. Parent-verified publication recreated its commits as hosted `b62a4dc4164e508ea5f2869f2beaeea3b3bc2d23` with identical tree `6552278b9fe9ab6c8448a207856e3400c87ba607`. Published identity is parent evidence; the verifier did not independently repeat that GitHub readback. The local all-height fixture ancestor is `f15df0f8207ca337eafe2a8b54befd4754b10389`; the boundary fixture ancestor is `2862c6959abf9a1b4f2115e0be334beb036644e3`.

No existing theorem, frozen contract, original fixture, registry, source lock, calibration, PR333/main state, or scientific claim was changed by verification. `proof_acceptance=false`, `independent_supplier_admitted=false`, and `full_qualification=false` throughout.

## 2. Completed evidence

| Check | Result | Evidence |
| --- | --- | --- |
| Official Lean 4.35.0 archive authentication | PASS: 12,770 selected runtime members, zero errors; 2,832,962,164 compared bytes | `runtime-authentication/runtime-receipt.json`, `runtime-members.jsonl`, `runtime-authentication.log` |
| Current qualifier's live runtime revalidation after the first executor restart | PASS in 14.82 seconds | `runtime-live-validation-after-recovery.json` |
| Independent generic endpoint fixture | BLOCKED_ENVIRONMENT, exit 1 at first import: `Mathlib.Analysis.Normed.Group.Tannery.olean` missing | `fixture-generic.json`, `fixture-generic.log` |
| Four-scope R2 probe generation | PASS_SOURCE_GENERATION_ONLY: ten comparisons, all four independent fixtures, rigid consumers | `r2-probes/probe-source-manifest.json`, `generate-probes.log` |
| Original S2 negative controls | All four generated; NOT_RUN; no false-proposition rejection | `original-s2-probes/`, `original-s2-probes.log` |
| Probe Python controls | 13/13 normal and 13/13 optimized PASS after exact sparse materialization | `probes-normal-restored.log`, `probes-optimized-restored.log` |
| Qualifier Python controls | 15/15 each mode PASS | `qualify-normal.log`, `qualify-optimized.log` |
| Analytic verifier Python controls | 25/25 each mode PASS | `analytic-normal.log`, `analytic-optimized.log` |
| Latest hosted R2 job readback | Composition job 148768976096 on run 48434335384 remains queued | Connector result in verifier transcript; no proof jobs visible |

That is **53 passing Python control tests in each mode, 106 executions total**. They verify the machinery, not the mathematical candidates.

## 3. Runtime identity and its snapshot boundary

- Compiler: Lean 4.35.0.
- Compiler commit: `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Compiler executable SHA-256: `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`.
- Official archive: 594,481,375 bytes.
- Archive SHA-256: `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`.
- Selected-member manifest SHA-256: `6189149fcdc75936e1374af4d88b384b4ec1e69d8d17a9a53cfcd5f8fa259520`.
- Runtime receipt SHA-256: `056a48266779f596bc1642e4cbf142476781d9f665f9b4631f14f83b81366b54`.
- Authentication completed: 2026-12-10 00:37:04 UTC.

These receipts authenticate their observed runtime snapshots. They do not authenticate the runtime after another executor reset. The final packaging recovery did **not** rerun runtime authentication; no current-runtime claim is made after the second reset.

The older historical receipt was correctly rejected by the current qualifier because its authenticator source hash had changed. The rejection was not bypassed: the unchanged current authenticator was run against the already existing official archive and produced the fresh receipt above. The original source-hash rejection was observed in the tool transcript; it is not misrepresented as a separately saved raw log.

## 4. Independent fixture failure, precisely

The fixture SHA-256 is `7a8dca54ccff8001a43c132920e005bccf82c72c425048d2166061e72cd4ea70`. The fresh execution lasted 6.38 seconds and returned exit 1:

```text
ExpectedEndpointGeneric.lean:1:0: error:
object file
'/workspace/scratch/ea6e8b13419d/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Normed/Group/Tannery.olean'
of module Mathlib.Analysis.Normed.Group.Tannery does not exist
```

No candidate was elaborated. This is not a valid negative control. The original four negative controls—WrongExponent, MissingAvoidance, MovingPrime and ReversedViolation—never reached their intended exact-type diagnostic.

## 5. Dependency recovery actually attempted

Eleven exact baseline registry source paths, 67,176 bytes total, were materialized through sparse checkout and checked against the assigned commit. No tracked source content changed. This resolved the initial probe-test sparse-file errors; their original failure logs remain preserved. The initial import-order failure also arose while registered dependencies were absent from the sparse working tree and disappeared after restoration.

The final source import plan, using the existing generator's comment-aware parser and treating the Lean `all` import keyword appropriately, found a **2,060-module generic package cone**, with **702 missing compiled modules** across the original caches.

After the first executor restart freed temporary storage and memory, recovery began in `/tmp/r3-s2-cc4f/objects`. All peer source/cache inputs were read-only. The first sequential run compiled **42 dependency modules successfully**. On coordination instruction, that runner was intentionally interrupted and resumed with two dependency-ready workers, each limited to 2 GiB and 180 seconds per module, with a 2.5 GB output cap. Successful objects were reused only after matching their recorded SHA-256s. Incomplete task-owned outputs were removed before resumption.

While other lanes populated shared temporary storage, observed available memory dropped from about 7.1 GiB to 1.3 GiB. The parallel recovery recorded an **empty-log signal-9 exit** for `Mathlib.Algebra.Module.Submodule.LinearMap`. This is a resource interruption under observed memory pressure; the log does not prove its direct cause and does not establish a source or mathematical error. Both recovery sessions were intentionally stopped, with exit 130 retained as tool observations. No build was deliberately left running.

A newly populated peer cache at `/tmp/pr333-r3-gwin-mathlib`, using a symlink to the same pinned Mathlib source, then contained **700 of the 702 missing module objects**. Only `Mathlib.Analysis.Normed.Group.Tannery` and `Batteries.Data.List.Count` remained absent from the inspected roots. Complete new peer package/object authentication was not completed.

The attempt to preserve successful dependency objects and authenticate/link that new cache **never launched**: execution failed at CreateProcess with transport disconnection and a 45-second recovery timeout. The executor reported offline. No fixture was rerun against that newly observed cache.

Following the second recovery, a single cheap existence scan confirmed `/tmp/r3-s2-cc4f/objects` is absent. Thus **all 42 successful dependency object files are missing**. Their source identities, successful command receipts, object SHA-256s and raw logs survived in workspace evidence, but an object hash is not a retained object. The attempted partial-object archive was never created. This loss prevents future independent byte reconstruction from those objects alone and is explicitly recorded in `PHASES.json`.

### Two execution outages

1. First reconnect: tool execution failed with `exec-server transport disconnected; executor key changed during session recovery`. On recovery, `/tmp` was empty while workspace evidence persisted. Runtime live revalidation subsequently passed.
2. Second reconnect/offline: the cache-preservation/authentication command failed before starting with `recovery timed out after 45s`. On the later recovery, temporary objects were gone. No further build, cache recovery or runtime authentication was attempted during packaging.

These transport errors are observed tool-transcript evidence, not invented raw log files.

### Census correction

`generic-dependency-census.json` is the first naïve diagnostic and includes import-looking text in comments; it is **superseded**. Do not quote its 9,047-module count. The corrected comment-aware census still records the `all` keyword as a provisional token. `generic-cone-build-plan.json` removes that keyword and gives the authoritative **2,060 / 702** counts.

## 6. All ten existing R2 root dispositions

Every root below remains `CANDIDATE_UNCOMPILED`. All candidate compilation, literal type/universe/binder checks, target axiom checks, dependency closure, fresh kernel, repeat, dependency rebuild and alternate phases are NOT_RUN.

| Root ID | Scope | Root short name | Independent fixture phase |
| --- | --- | --- | --- |
| R2-07.01 | s2-endpoint-generic | `eventual_residue_bound_of_strict_locations` | BLOCKED_ENVIRONMENT_MISSING_TANNERY_OLEAN |
| R2-07.02 | s2-endpoint-generic | `strict_residue_majorant_tendsto_zero` | BLOCKED_ENVIRONMENT_MISSING_TANNERY_OLEAN |
| R2-07.03 | s2-quantization | `one_le_height_scaled_weightedResidue_of_ne_zero` | NOT_RUN_ORDERED_AFTER_GENERIC |
| R2-07.04 | s2-quantization | `one_le_normalized_weightedResidue_of_ne_zero` | NOT_RUN_ORDERED_AFTER_GENERIC |
| R2-07.05 | s2-quantization | `weightedResidue_eq_zero_iff_total_orders_eq` | NOT_RUN_ORDERED_AFTER_GENERIC |
| R2-07.06 | s2-quantization | `weightedResidue_eq_zero_of_normalized_norm_lt_one` | NOT_RUN_ORDERED_AFTER_GENERIC |
| R2-07.07 | s2-endpoint-actual | `primeError_eighth_coefficient_one_of_boundary_cancellation` | NOT_RUN_ORDERED_AFTER_GENERIC |
| R2-07.08 | s2-endpoint-actual | `primeError_eighth_little_o_of_boundary_cancellation` | NOT_RUN_ORDERED_AFTER_GENERIC |
| R2-07.09 | s2-endpoint-actual | `primeError_little_o_of_closed_residue_cancellation` | NOT_RUN_ORDERED_AFTER_GENERIC |
| R2-07.10 | s2-growth | `cofinal_primeError_amplitude_violations_of_untwisted_zero` | NOT_RUN_ORDERED_AFTER_GENERIC |

New actual Round 3 modules `SelectedPrimeAllHeights` and `SelectedPrimeBoundaryBudget` are also `CANDIDATE_UNCOMPILED`; no new fixture reached compilation. No existing conditional endpoint result is reclassified as an independent supplier.

## 7. Original units and missing qualification

| Unit | Disposition |
| --- | --- |
| S2.01 | Conditional support unchanged; no new qualification in this round. |
| S2.02 | Conditional receiver unchanged; its supplier remains a premise. |
| S2.03 | Historical calibration isolated, untouched and not replayed. |
| S2.04 | OPEN_MATHEMATICS; no independent supplier or claim admission. |

Full authenticated compact-stage preparation, target stock elaboration, exact consumers, target axioms, four-channel closure, fresh kernel/repeat, independent dependency rebuilding and alternate checking remain unperformed. Narrow runtime and dependency-source checks are not substituted for those phases. The unchanged ten-root source-generation packet and the 106 Python controls supply no proof acceptance.

## 8. Raw evidence identities and completeness

All recorded dependency command logs, the fixture log, the runtime log and the six passing Python control logs were verified present during packaging. The missing items are the 42 temporary successful dependency objects and the never-created partial-object archive. No target objects or dependency-closure exports were produced.

| Evidence path relative to this directory | Bytes | SHA-256 |
| --- | ---: | --- |
| `fixture-generic.log` | 300 | `5e0c5b9a3663d68c14dba37571dc3d91d92c567a40f09937870496392bc2465c` |
| `runtime-authentication.log` | 515 | `bdc511419e02f1a08ca2a9a4e07c4878f35cca5a36b452bedfa5f0e6d5b8015b` |
| `runtime-authentication/runtime-receipt.json` | 2504 | `056a48266779f596bc1642e4cbf142476781d9f665f9b4631f14f83b81366b54` |
| `runtime-authentication/runtime-members.jsonl` | 6749543 | `6189149fcdc75936e1374af4d88b384b4ec1e69d8d17a9a53cfcd5f8fa259520` |
| `runtime-live-validation-after-recovery.json` | 240 | `601fde757d6eab52e34a16ee1ee56eabdcc6f728e048942d9fdb2a247b0076f6` |
| `probes-normal-restored.log` | 112 | `994fa41b5db97edf774f5831a197ef137e738855e7fcbd41950a2fd91445c284` |
| `probes-optimized-restored.log` | 112 | `8841a9c324a01dfe08577ba9094c52ef77f76b0b37e8e7616ee1591548ae424e` |
| `qualify-normal.log` | 114 | `c39c88100a3b6b5a07400fd4f9264af9dcb67d8bf0752a29fda6fee19edc8cbc` |
| `qualify-optimized.log` | 114 | `c39c88100a3b6b5a07400fd4f9264af9dcb67d8bf0752a29fda6fee19edc8cbc` |
| `analytic-normal.log` | 124 | `f6fc0ec1702166afeea09959b9da2f986cb5726fc6c2b3e97ce1885cc8431b65` |
| `analytic-optimized.log` | 124 | `6e8e0232dc0c76f2ba4564508bbbd9895fd65609e06498794544962b6668f6e8` |
| `dependency-build-results.jsonl` | 46928 | `f7b50747638130713b4883a492d2c9825a46555faa90ca07a680087b01f3dbc7` |
| `dependency-build-results-v2.jsonl` | 1087 | `d7a74377517dbd5aa74716f4f411fbde4a95307e8bf812be10438440cfd47247` |
| `dependency-build.log` | 589 | `b952692c0dda04a285aa65906035f6d9fac845371df936da983d58d729a9e786` |
| `dependency-build-v2.log` | 233 | `c2c63ea3958044a03460fdb84d2b744df1cf7d1d5d39d13e16d143217ff8b67e` |

`PHASES.json` contains the complete per-file inventory, all 43 dependency attempts (42 successes and one signal kill), their recorded source/object hashes and current object absence, per-root phases, source context and all unperformed gates. Its SHA-256 is `5f72d018a3d964f85cd68155eda193ee675419678ca5f2aca2e445ffdddc04c6`.

## 9. Smallest next execution

Recover the pinned dependency cache under coordinated memory ownership, authenticate its source/package identities and object inventory, then compile the **unchanged independent generic fixture first**, followed by `EndpointResidueControl` and the existing generated exact consumer. Continue with quantization, growth and actual endpoint only after the required generic scope. If temporary caches vanish, prior observed availability is not reusable proof evidence.

The current compact driver also requires an authentic source stage. Direct narrow fixture/candidate checks must remain labelled separately from full composed-head qualification. Do not launch redundant broad CI, alter pins, bypass a preflight or promote any original unit.
