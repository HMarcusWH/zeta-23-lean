# Family003 import mode and minimum source scope review

Review date: 2026-12-10. This is a source review and a record of already completed read-only dependency analysis. It adds no compiler run, extraction, source repair, or target qualification. The authenticated source remains commit `26ff6788d9bb4633273d751108b99ea205c688b9`, tree `ae7e7ae85bfa407baf08ef6cd75de6d106665d9c`.

## Import mode of the actual first step

The first scheduled compilation is `Zeta23Arithmetic.Lib.General.LinearAlgebra.Base` in phase `fixture_dependencies`, at index 0. Its source is:

`/dev/shm/r3-gwin-followup/receiver-projection-sources/sources/Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.lean`

Its SHA256 is `6a35cf7250f075d7fb1df15085a079934b15ddadfd7d9c4151b67e16062a1cf5`. The unchanged header contains literal `import Mathlib` and no `module` declaration.

The pinned Lean 4.35.0 source establishes the resulting mode:

- `Lean/Elab/Import.lean`: `HeaderSyntax.isModule` depends on the source's `module` token. `processHeaderCore` chooses `.private` when `isModule` is false and `.exported` for a non-server module-system import.
- `Lean/Environment.lean`: recursive import processing sets `importAll := globalLevel == .private || importAll && i.importAll`. Thus the umbrella Mathlib file's own public imports do not stop the legacy importing file from selecting private import data.
- `lake/Lake/Build/Module.lean`: ordinary Lake obtains the setup's `isModule` field from the parsed source header. The inspected canonical profile and central direct elaboration commands add no override.
- `Lean/Setup.lean` and `Lean/Elab/Frontend.lean`: Lean technically permits a custom setup record with `isModule = true`, even without a source `module` header. **No module-setup override occurs in the authenticated canonical recipe.** Introducing one would change import and elaboration mode, so it is not an unchanged replay or a cache-only adjustment.

These runtime files were read under:

`/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux/src/lean/`

Runtime compiler commit: `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

The reconstructed canonical configuration is:

`/dev/shm/r3-gwin-followup/receiver-projection-sources/inspected-compact-lakefile.toml`

Configuration SHA256: `8f8e65664a425e1b6d3d1323d1e41df5ba7c603b7bdabe3976ddd7f253aeb272`.

This establishes a resource-relevant import mechanism. It does not prove that the import mode alone caused any observed timeout or predict how much memory a complete import will require. No alternative module mode was executed.

## Exact source dependency counts

The counts below were recomputed from actual prepared import headers, with nested comments ignored, using the existing authenticated source schedule.

| Scope | Local source compilations | Mathlib dependency requirement |
| --- | ---: | --- |
| Original nonvanishing proof alone, separately labeled diagnostic | 2,943 external sources | 275 direct Mathlib roots, covered by the restored 4,143-archive cone |
| Original proof plus unchanged `Family003Expected`, separately labeled expectation check | 3,016: 2,943 external + 72 project dependencies + 1 fixture | Includes literal `import Mathlib`; full 9,031-archive acquisition |
| Existing six-root schedule through compilation of Nonvanishing | 3,017: 72 project dependencies + both fixtures + 2,943 external sources | Full Mathlib |
| Existing six-root schedule before exact checks and controls | 4,144 source compilations | Full Mathlib |
| Complete prepared six-root schedule | 4,150 steps, including checks and controls | Full Mathlib |

The first two rows are dependency comparisons, not newly accepted central scopes. The existing unchanged central `family003` scope still contains all six roots. Compiling a root alone does not establish its exact expected type or qualify that scope.

The external cone consists of 2,924 OAI, 4 PrimeNumberTheoremAnd, and 15 RellichKondrachov sources, totaling 25,324,701 source bytes. Its only non-Mathlib external import is `Lean.Elab.Tactic.Omega`.

`OAI.NumberTheory.DirichletL.Nonvanishing` directly imports:

```lean
import OAI.NumberTheory.DirichletL.Foundation
import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional
```

Those imports transitively require the full 2,943-source external cone. The original source SHA256 is `d98c4a7e074469b429890e1c21b8cc76c410026525a776895293cdc0f9e6ae89`.

The all-six project cone contains 1,198 sources: 72 needed before the fixtures and 1,126 remaining receiver candidate sources. Those project sources total 11,611,338 bytes. Including the external sources, both literal fixtures, and the composition module, the 4,144 compilation inputs total 36,941,527 bytes. These counts exclude the already compiled official Mathlib and runtime dependencies.

The six-root schedule contains these phases:

| Phase | Steps | Source bytes |
| --- | ---: | ---: |
| Fixture dependencies | 72 | 421,833 |
| Literal fixtures | 2 | 3,313 |
| External candidates | 2,943 | 25,324,701 |
| Receiver candidates | 1,126 | 11,189,505 |
| Composition | 1 | 2,175 |
| Six-root exact types, binders, and axioms | 1 | 10,046 |
| Positive control | 1 | 2,215 |
| Negative controls | 4 | 8,838 |

No timing estimate is inferred from these counts.

## Literal fixtures and principal-character exception

The two unchanged fixtures have the same direct imports:

```lean
import Zeta23Arithmetic.New.Data.Different
import Zeta23.Step4Compression.Weighted.S1.Targets
```

Their shared dependency cone contains literal bulk Mathlib imports. The 4,143-archive external cone is therefore insufficient for the actual fixture-first schedule even before an external candidate is compiled.

The existing schedule positions are:

- Index 0: `Zeta23Arithmetic.Lib.General.LinearAlgebra.Base`.
- Index 72: literal `Family003Expected`.
- Index 73: literal `FamilyReceiverExpected`.
- Index 74: original `OAI.NumberTheory.DirichletL.Arithmetic.EisensteinCoordinates`.
- Index 3016: original `OAI.NumberTheory.DirichletL.Nonvanishing`.
- Index 4143: `Family003Selector` composition.
- Index 4144: all-six exact types, binders, and axioms checks.

The original nonvanishing statement retains the complete exception:

```lean
∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
  (7 / 8 : ℝ) < s.re →
  ¬ (χ = 1 ∧ s = 1) →
  _root_.DirichletCharacter.LFunction χ s ≠ 0
```

That same exception is present in the expected definition and in the receiver premise. Its omission remains a separate negative control. No proposition, binder, premise, receiver range, source import, or fixture was changed for this review.

The six roots remain the original nonvanishing theorem; the linear selector; the quadratic selector; the closed populations theorem; the restricted populations theorem; and the conditional prime-error power-tail receiver.

## Existing source-specific objects

The completed read-only search covered `/workspace/scratch`, `/tmp`, and `/dev/shm`, including hidden and ignored files. It searched `.olean*` paths for OAI, Family003, FamilyReceiverExpected, PrimeErrorContourShift, and the umbrella Mathlib object:

```bash
rg --files --hidden --no-ignore -g '*.olean*' \
  /workspace/scratch /tmp /dev/shm |
rg '/OAI/|/Family003[^/]*\.olean|/FamilyReceiverExpected\.olean|/PrimeErrorContourShift\.olean|/Mathlib\.olean'
```

The command produced no output; the final matcher returned exit 1. No source-specific reusable object was identified in those locations at search time. This observation precedes the parent's planned full-Mathlib extraction. It is not a claim about a later filesystem state or undisclosed locations. No objects were reused.

## Next execution boundary

The next proposed action is one real fixture-dependency step, after extraction and verification of both the existing and new official cache bindings. The already prepared runner accepts both binding records, a fresh output directory, `--max-steps 1 --memory-mb 4096 --timeout 300 --execute`, and records exact commands, logs, process/RSS samples, timeout state, source/compiler hashes, and output hashes where present.

The prior GaussSum-only `-M1024` diagnostic reached sampled RSS 2,319,859,712 bytes and terminated with an actual Lean memory-limit exception. Thus `-M4096` must not be reported as a hard process-RSS ceiling. The previous first-source probe timed out; that observation is not an OOM diagnosis.

No extraction, compiler invocation, or proof-check result was added by this review. A later execution addendum must use the actual new receipt. **No target qualification, closure pass, alternate-kernel pass, independent repeat, or canonical admission is claimed.**

## Evidence identity

Source schedule:

`/workspace/scratch/db99f545cc66/followup/family003/source-schedule-01/execution-plan.json`

Schedule SHA256: `8c79b0dfaea9221e6d816f394127c197e9d399688c03ea34e70b6f8b9e73c2f1`.

Upstream source receipt SHA256: `3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b`.

The companion `IMPORT_MODE_AND_SCOPE_REVIEW.json` records these previously computed observations in machine-readable form. This review is appended evidence and does not replace or rewrite any sealed manifest.
