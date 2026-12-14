# R3-05 verification supplement

Date: 10 December 2026. Scope: the three existing R2-05 supplemental scopes and original S34S.04 definition/selector routing. No original source, pin, seal or registry was changed by this subtask. Assigned baseline: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.

## Result and qualification boundary

The 18 R2 candidates remain **CANDIDATE_UNCOMPILED / BLOCKED_ENVIRONMENT**. Fresh source generation binds their source and independent fixture bytes to the assigned baseline, but the first unchanged project import exits 1 because the pinned Mathlib umbrella object is absent. This is a dependency-object failure before candidate elaboration, not a proof rejection. Both independent supplier obligations remain OPEN.

| Check | Observed result | Authority limit |
| --- | --- | --- |
| Existing narrow generator, normal/optimized Python | 18 comparisons in 3 scopes generated in each mode | Source bindings and literal comparison source only |
| Existing probe-generation mutation/source controls | 13/13 PASS in each Python mode | Tests do not invoke Lean |
| Existing exact algebra and boundary controls | 14/14 PASS in each Python mode | Exact control results, not candidate proof checks |
| Lean version and executable digest | Matches pinned Lean 4.35.0 and executable SHA-256 | Executable identity only; no new full runtime-member audit |
| Unchanged Common.Definitions preflight | EXIT 1, missing Mathlib.olean | No project object or candidate elaboration |
| Existing standalone positive comparator | TIMEOUT after 30 seconds; empty log | No positive qualification and no source rejection |
| Wrong-proposition comparator | Runner interrupted before completed receipt | No intended rejection observed |
| Other three negative comparator controls | NOT RUN after positive prerequisite timeout | No rejection claimed |
| Literal candidate type, universe/binders, axioms | NOT RUN | Blocked before fixture/candidate compilation |
| Full four-channel proof closure, independent dependencies, alternate checker | NOT RUN | No transitive dependency-cut or full-qualification claim |
| Candidate fresh object repetition | NOT RUN | Source generation repetition is not object repetition |

## Executor restart and retained evidence

The initial execution wrote evidence under `/tmp/r3s34-qualification`. The executor restarted, removing `/tmp` and `/dev/shm`; those initial raw files are missing. Exact outcomes and the observed preflight/empty-control hashes remain in tool history and are recorded separately in `environment_restart_recovery.json` and `comparator_control_disposition.json`. The comparator timeout was not rerun or relabelled.

The bounded generator, 13 source controls, 14 algebra controls, compiler version and unchanged dependency preflight were subsequently reexecuted, writing raw logs and command records immediately to the persistent workspace. These are fresh reexecutions, not recovered original files. The individual command JSONs give their actual exit and status; `execution_summary.json` records the final reexecution outcomes. No candidate elaboration was performed in either session.

## Exact environment and blocking observation

Observed compiler:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

Compiler executable SHA-256: `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`.

Inspected Mathlib source HEAD: `56a005855ea17e0b0958f73ec801ae140b0a1679`. Cached package objects were not independently rebuilt or authenticated by this subtask. `environment.json` records actual compiler path and full LEAN_PATH. No pin change, cache reset, broad build or CI dispatch occurred.

The unchanged input was `Zeta23/Step4Compression/Common/Definitions.lean`, SHA-256 `8c0005c59068b4bc82ecfb1bb2a4dda8807eb4c1c60828cfb3ba5fdf2b3640d9`. Diagnostic:

```text
/workspace/scratch/76d4383f8447/pr333-r2/Zeta23/Step4Compression/Common/Definitions.lean:1:0: error: object file '/workspace/scratch/ea6e8b13419d/mathlib/.lake/build/lib/lean/Mathlib.olean' of module Mathlib does not exist
```

Exact invocation and exit status are in `common_definitions_preflight.json`. The initial observed raw-log SHA-256 was `fae0b0edf13f2f99c5783a19371df0934b33250c7e4e294315c42e78396abd4f`; the retained reexecution JSON records its actual new log hash. All three selected candidate modules and S34Slack.Targets have a source import path to this unchanged module; `common_dependency_paths.json` records those paths. This import inventory is not a transitive proof closure.

The existing `qualify.py stock` phase was not run: an authenticated compact stage with the necessary dependency objects was unavailable. The narrow generator and isolated direct dependency preflight do not bypass or replace that gate. No candidate repair is justified by these observations.

## Existing 18-root inventory and phase dispositions

`r2_root_dispositions.json` retains every original supplemental field, source/fixture SHA-256 and Git blob, exact root and expected declaration. Additional R3 fields record the same pre-candidate blocker for each root, with every unexecuted proof phase explicit.

- `R2-05.01`–`R2-05.08`: actual-clearance, eight roots.
- `R2-05.09`–`R2-05.12`: balanced-tolerance, four roots.
- `R2-05.13`–`R2-05.18`: window-countermodel, six roots.

The four fixture aliases are `R2Expected.F011` through `R2Expected.F014`. Existing generation includes support candidates `M47FrameRank` and `M47ActualRowRank` in its compile plan; these are not additional R2-05 comparisons. Generated files and unmodified comparator source are preserved in both normal and optimized probe folders. `source_repeat_comparison.json` records comparison of all generated Lean files and finite-control logs. This is explicitly SOURCE_ONLY repetition.

## S34S.04: manual source comparison, no Lean equality receipt

The existing independently expanded source is `verification/step4-pr333/reviews/s34slack_20261209/S34SlackDefinitionExpected.lean`; its existing consumer is `S34SlackDefinitionCheck.lean`. Both files were inspected and copied unchanged into `inspected_source` with hash records. The three proposed `rfl` comparisons cover the residual, good-prime predicate and supplier predicate. None compiled in this subtask.

Direct source inspection finds exact agreement of the intended definitions: same prime d in both errors; `t = 10^6 log x`; one coefficient `A` in `[0, exp t]` chosen before all `u` in `[t,t^2]`; the full signed residual; positive tolerance and constant; x at least 2; a fixed constant for all complete cofinal first-scale windows `[Y,Y^(3/2)]`; and CountRich only after each fixed-prime good predicate is established. This is a MANUAL_SOURCE_MATCH finding, not a checked definitional equality or proof authority.

## Original units, selector groups and terminal routes

`original_unit_dispositions.json` preserves all 16 original unit rows and fields from authoritative current `UNIT_ROUTES.json`, including exact statement, frozen roots, actual mappings, prerequisites and alternative groups. No original disposition or accepted-selector field was promoted.

| Receiver group | Gamma route | Retained route |
| --- | --- | --- |
| Balanced selector | `rh_of_countRich_balanced_windows` calls `exists_window_sub_mul_le_gamma` through the selector receiver | `rh_of_countRich_balanced_windows_retained_window` supplies `IsPolar.exists_window_sub_mul_le` |
| Relaxed-power selector | `rh_of_relaxed_power_supplier` supplies `exists_window_sub_mul_le_gamma` | `rh_of_relaxed_power_supplier_retained_window` supplies `retained_selector` |

These are direct source call observations, not qualified transitive dependency cuts. Both accepted-selector fields remain null. The matching expected proposition may coincide while the analytic provenance differs; no equality of dependency authority is inferred.

All four terminal bodies remain in `Terminal.lean`: balanced Gamma, balanced retained, relaxed-power Gamma and relaxed-power retained. Their apparent closed terms call the pre-existing supplier names in `IndependentSupplier.lean`, which import `Continuation.HybridCompletionSuppliers` and `Continuation.M26Downstream`. The balanced source goes via `m26_parameter_balanced_of_twelve`, `twelve_remainder_of_tagged_row_pos` and `m50_tagged_supply_of_m48_hybrid`; the power source consumes the eighth component of `shared_targets_via_m48_hybrid`. These are existing hybrid/attributed routes, not new independent suppliers. The four independently supplied terminal obligations remain BLOCKED.

## Smallest next verification action

Restore the exact pinned dependency objects in an authenticated compact stage and rerun the recorded unchanged Common.Definitions import. If it passes, run the four independent fixture modules before fresh candidate modules, then existing positive/intended-negative controls and scope consumers under the unchanged existing qualifier. Subsequent exact type/binder/universe/axiom, closure, identical-path object repeat, independent dependency and alternate gates remain necessary. S34S.04's three literal equality checks and the two separate selector choices must be qualified alongside their original receiving routes.

`proof_acceptance=false`; `independent_supplier_admitted=false`; `RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN`.
