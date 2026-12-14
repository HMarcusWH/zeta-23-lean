# Family003 final execution addendum

Recorded on 2026-12-10. This addendum preserves the parent's completed full-cache restoration and real fixture-first step 0. It does not replace the earlier source reports, import-mode review, or evidence manifests.

## Outcome

**The complete requested Mathlib cache was restored and revalidated, but the first real fixture-dependency compilation reached its declared 300-second watchdog. No target root was checked. All six Family003 target statuses remain NOT_RUN.**

The execution used source commit `26ff6788d9bb4633273d751108b99ea205c688b9`, tree `ae7e7ae85bfa407baf08ef6cd75de6d106665d9c`, and schedule SHA256 `8c79b0dfaea9221e6d816f394127c197e9d399688c03ea34e70b6f8b9e73c2f1`. Later tool-only source changes, if any, do not alter this recorded execution identity.

This was the prepared narrow direct elaboration schedule. It was not a completed canonical preparation or central target qualification.

## Complete dependency restoration

The final union covers **9,031 official cache archives**, **117,403 retained artifacts**, and **6,438,100,357 retained artifact bytes**. The umbrella Mathlib object is present in the restoration record.

| Binding group | Archives | Artifacts | Pre-execution binding verification |
| --- | ---: | ---: | --- |
| `extract-01` | 4,143 | 53,859 | PASS |
| `full-extract-01` | 4,091 | 53,183 | PASS |
| `full-extract-02` | 797 | 10,361 | PASS |
| Union | **9,031** | **117,403** | **All three groups revalidated** |

The first full extraction attempt retained an `INCOMPLETE` receipt after contributing its 4,091 archives. The later extraction supplied the remaining 797. That intermediate receipt is preserved. The final union and all three binding groups passed the recorded byte revalidation before step 0; the earlier `RECHECK_PENDING` aggregate receipt is retained as a historical stage rather than silently rewritten.

The relevant aggregate evidence is `full-cache-restoration-manifest.json` and `full-cache-final-revalidation.json`. The three full raw verification logs are preserved under `final-execution-01/`. They report 53,859, 53,183, and 10,361 authenticated artifacts respectively. This is official dependency-cache restoration, not an independent source rebuild and not proof acceptance.

## Actual first compilation

The attempted module was `Zeta23Arithmetic.Lib.General.LinearAlgebra.Base`, index 0 in `fixture_dependencies`:

`/dev/shm/r3-gwin-followup/receiver-projection-sources/sources/Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.lean`

Source SHA256: `6a35cf7250f075d7fb1df15085a079934b15ddadfd7d9c4151b67e16062a1cf5`.

The command recorded in the raw receipt was:

```bash
/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux/bin/lean \
  -j1 -M4096 --profile --tstack=400000 \
  -DmaxHeartbeats=4000000 \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 \
  -Dpp.unicode.fun=true \
  --root=/dev/shm/r3-gwin-followup/receiver-projection-sources/sources \
  -o /dev/shm/r3-gwin-followup/family-narrow-execution-01/objects/Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.olean \
  /dev/shm/r3-gwin-followup/receiver-projection-sources/sources/Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.lean
```

| Recorded observation | Result |
| --- | --- |
| Compiler | Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Compiler SHA256 | `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38` |
| Declared watchdog | 300 seconds |
| Observed duration | 300.74792833800166 seconds |
| Timeout | `true` |
| Exit code | `-9`, following the watchdog termination |
| Maximum sampled RSS | 3,308,531,712 bytes |
| Raw process samples | 151 |
| Compiler log | Empty, 0 bytes |
| Recorded output objects | None |
| Target-root checks | 0 |
| Receipt status | `FAILED_OR_BLOCKED_NARROW_STEP` |

The process-sample maximum independently agrees with the receipt. The source hash was rechecked while preserving these records. The preservation copies of the receipt, samples, log, and cache-verification logs are byte-identical to their raw originals.

The observation is a **declared watchdog timeout**. The empty log supplies no Lean memory exception or missing-import diagnostic, and exit `-9` following the watchdog is not evidence of an operating-system OOM kill. The sampled RSS is an observed maximum, not a proof of the process's absolute peak or the amount required to finish. `-M4096` is not treated as a hard process-RSS ceiling.

Because step 0 did not complete, neither literal expected fixture was compiled by this schedule, and no external source, receiver, composition, exact type/binder probe, or proof negative control was reached.

## GaussSum and the earlier diagnostics remain distinct

All **13 artifacts** for `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum` were restored and authenticated from archive `bfcbce1f65be7216.ltar`. They belong to the first binding group, which was revalidated again before the final step. Therefore the original missing-GaussSum-artifact obstacle is resolved at the cache layer.

The already preserved GaussSum-only legacy import diagnostic remains a separate observed failure:

- Memory option `-M1024`, watchdog 180 seconds.
- Actual duration 146.20429889700063 seconds; exit `-6`; timeout `false`.
- Maximum sampled RSS 2,319,859,712 bytes.
- No object and no post-import marker.
- Actual log: `libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)`.

That was an explicit Lean memory-limit exception. It was not the final step-0 result and was not an OS OOM diagnosis. The still earlier unchanged 740-line EisensteinCoordinates probe used `-M2048` and reached its 240-second watchdog with a blank log and no object. The three observations must not be conflated.

## All six target checks remain unexecuted

| Target root | Final exact-check status |
| --- | --- |
| `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re` | NOT_RUN |
| `Step4Family003.linear_selector` | NOT_RUN |
| `Step4Family003.quadratic_selector` | NOT_RUN |
| `Step4Family003.closed_populations` | NOT_RUN |
| `Step4Family003.restricted_populations` | NOT_RUN |
| `Zeta23Arithmetic.Research.Step4Compression.Continuation.primeError_power_tail_of_seven_eighths` | NOT_RUN |

The exact sources and fixtures retain the complete principal-character exception `¬ (χ = 1 ∧ s = 1)`. The selector schedules, receiver ranges, and the 5/48 decay rate are unchanged. Source authentication and restored dependency objects do not substitute for checking those targets.

No source projection, pinned recipe, literal fixture, central guard, registry, or seal was modified for this execution or preservation. The actual command contains no `--setup`; **there is no hidden module-setup override**. The first source still has plain `import Mathlib` and no `module` header, matching the authenticated legacy import mode documented in `IMPORT_MODE_AND_SCOPE_REVIEW.md`.

Stock target qualification, closure, alternate-kernel checking, and independent repetition remain NOT_RUN. Canonical admission and proof acceptance remain false. No compiler was invoked while producing this addendum.

## Preserved records

The raw files are under:

`/workspace/scratch/db99f545cc66/followup/family003/final-execution-01/`

- `cache-verify-000000-00.log`
- `cache-verify-000000-01.log`
- `cache-verify-000000-02.log`
- `step-000000.command.json`
- `step-000000.process.jsonl`
- `step-000000.log`
- `PRESERVATION.json`

Key receipt SHA256: `d9a8f9ec019ed95ecb794356c373a3417a1e75e811ee660695edc0622b04a0e7`.

Raw process metrics SHA256: `172cb112b564778142a8f98596f609a9dbf48d9a5f3af6f8d3100b42b1edf328`.

The companion `FINAL_EXECUTION_ADDENDUM.json` records the execution outcome and every target's status. `FAMILY003_FINAL_EXECUTION_EVIDENCE.json` is a new append manifest covering the new Family evidence and binding it to the unchanged earlier manifest. All 33 files in the earlier manifest were checked and remain byte-identical.
