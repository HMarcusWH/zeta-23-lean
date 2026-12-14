# Fixed-scope S3 kernel adapter draft

This delivery adds executable **fresh stock-kernel replay and alternate-checker
adapters** for two specific existing/proposed stock and closure routes. It does
not change the existing R2 qualifier, the direct4 driver, the preflight, the
comparator, a frozen registry, or a mathematical candidate. The files are drafts
outside the source checkout. No Lean process, alternate checker, workflow write,
workflow dispatch, or hosted execution was performed for this delivery.

## Installation and fixed interfaces

The intended destination is
`verification/step4-pr333/r3-s3-followup-20261210/` for
`kernel_qualify.py` and `test_kernel_qualify.py`. Commit them before execution.
The adapter refuses to execute from an external draft path and authenticates
its own bytes against the requested clean source HEAD.

| Scope | Stock/closure driver | Exact consumer | Prerequisite evidence |
| --- | --- | --- | --- |
| `s3-original-direct4` | unchanged `direct4_qualify.py` | `R3DirectProbe.Check` | `direct4-stock.json`, `direct4-closure.json`, actual graph |
| `s3-actual-physical7` | separately proposed `actual7_qualify.py` | `R3RankPhysicalProbe.Check` | `actual7-stock.json`, `actual7-closure.json`, actual graph; that driver revalidates the same-head direct4 prerequisite |

The registered `s3-kernel-rank` scope continues to use **unchanged
`qualify.py alternate`**. It is not accepted as a third adapter scope. The hosted
draft uses unchanged `q.Commands` around its exact fresh consumer replay and
retains that command record separately.

## What the adapter enforces

Both route verifiers run before and after each new checker phase. Their existing
source, fixture, runtime, project-object, exact comparator, graph, origin and
forbidden-route checks remain authoritative. The adapter binds their receipt
and raw graph hashes, all external prerequisite objects, fixed root rows,
consumer module, helper source bytes and pinned tool binaries. Cached package
objects retain the original explicit limitation: **independent dependency
rebuilding has not been performed**.

The `fresh` phase runs `leanchecker --fresh --verbose` on exactly the completed
consumer module, using its authenticated object directory. It requires the
correct verbose replay marker once and exit code zero. This replays all imported
and defined constants into an empty stock-kernel environment. It does not
rebuild dependency source and is not an external verifier.

The `alternate` phase then:

1. Revalidates that fresh receipt and invokes the unchanged
   `verification/opica-native-terminal/checker-preflight.sh` through `q.Commands`.
   Real nonroot Linux user namespaces and Bubblewrap remain required. There is
   no sandbox-removal fallback or skip-preflight flag.
2. Uses unchanged `q.alternate_wrapper` and `q.alternate_config` to generate the
   challenge, actual solution, and separately invalid solution for all four or
   all seven exact rows. The challenge and invalid wrapper contain `sorry` only
   as external comparator controls; no project candidate is modified.
3. Compiles each wrapper and exports exactly its aliases plus unchanged
   `q.PRIMITIVES`. Export stdout is redirected to an exclusive new raw file;
   command stderr, exact argv, cwd, exit code and log digest are retained through
   unchanged `q.Commands`.
4. Runs the unchanged comparator with both Nanoda and the Lean default kernel
   enabled. Unchanged `q.check_markers` must find both acceptances in order.
5. Runs the separately exported invalid solution and applies unchanged
   `q.check_command_result(..., kernel_reject=True)`: exit 1, an axiom diagnostic
   containing `sorryAx`, and no success marker. A timeout, killed process or
   unrelated error does not qualify as rejection.
6. Revalidates both prerequisite drivers, exact commands, configs, wrapper
   sources/object variants, checker tools, preflight files, and raw export
   archives before creating the alternate receipt.

Adapter objects are stored outside the original stock/closure directories.
Gzip archives retain every original exported byte, including the invalid
control. The raw duplicate files are removed only after successful archive and
receipt verification. Failed phases retain their logs and explicit failure
record. No successful receipt asserts supplier admission, original-unit
discharge, independent dependency rebuilding, or full qualification.

## Commands after source commit and completed stock/closure

All paths must be absolute, and the adapter output must be separate from the
source checkout, stage, and stock/closure evidence. `fresh` creates a new output
directory; later phases reuse that same adapter directory.

```bash
python3 -B verification/step4-pr333/r3-s3-followup-20261210/kernel_qualify.py fresh \
  --repo /absolute/checkout --head FULL_SOURCE_COMMIT \
  --scope s3-original-direct4 --stage /absolute/source-stage \
  --evidence /absolute/direct4-proof --out /absolute/direct4-kernels

python3 -B verification/step4-pr333/r3-s3-followup-20261210/kernel_qualify.py alternate \
  --repo /absolute/checkout --head FULL_SOURCE_COMMIT \
  --scope s3-original-direct4 --stage /absolute/source-stage \
  --evidence /absolute/direct4-proof --out /absolute/direct4-kernels

python3 -B verification/step4-pr333/r3-s3-followup-20261210/kernel_qualify.py verify-alternate \
  --repo /absolute/checkout --head FULL_SOURCE_COMMIT \
  --scope s3-original-direct4 --stage /absolute/source-stage \
  --evidence /absolute/direct4-proof --out /absolute/direct4-kernels
```

For the seven proposed roots, use `--scope s3-actual-physical7`, their completed
actual7 evidence, and a distinct new adapter directory. The prerequisite driver
requires `--direct-out` for its stock phase; the kernel adapter recovers that
binding through the authenticated actual7 receipt.

`verify-fresh` separately revalidates the fresh-kernel receipt. Both verification
phases are read-only with respect to the proof/source inputs, apart from an
explicit failure record in the adapter evidence directory if verification fails.

## Isolated hosted draft

`step4-r3-s3-isolated-checkers-20261210.yml` is a proposed **one-job, one-pass**
workflow on the exact research branch, triggered only by a change to that new
workflow file. It has no pull-request trigger, manual dispatch, schedule,
cross-lane matrix or broad shared workflow invocation. It grants only contents
read permission to its job.

Its serial sequence is authenticated source/runtime/compact preparation,
targeted Python controls, existing M47 stock/closure/fresh/alternate,
direct4 stock/closure, the root-owned separate **metadata-only origin87 census**,
the seven proposed actual/physical roots, and their two fresh/alternate adapters.
The seven-root driver reuses the already authenticated direct4 dependencies;
it does not rebuild the arithmetic tree. The generic M47 stage is a source-only
copy created before any project compilation and revalidated by the unchanged
source receipt gate.

The workflow is deliberately **unpublishable until its exact source SHA is
bound**. The parent must also bind the optional Git bundle path/digest if the
remote lacks the exact local fixture ancestors. The bundle route verifies the
literal SHA-256, runs `git bundle verify`, imports the original Git objects,
and checks out the exact requested source commit. It never rewrites ancestry
or fabricates a source-preparation receipt. The workflow-definition commit is
retained separately from the source commit actually qualified.

The origin87 step calls the separately reviewed `origin87_qualify.py run` and
`verify` interface. It does not reinterpret metadata census success as proof
qualification for additional roots.

This draft performs **one hosted pass** and has no repeat or full-qualification
claim. Future repetitions must use identical absolute logical stage, fixture
and output paths. The actual M47 repeat has demonstrated that changing the
absolute fixture path can change the raw `.olean` bytes because diagnostic
filenames are embedded. Do not normalize object bytes, weaken the unchanged
comparison, or place `a`/`b` in compiled fixture/output paths. Use distinct
runners with the same paths, or archive an entire completed pass and repeat at
the original exact path in a fresh source/object stage.

The assignment permits isolated source work and requires the smallest relevant
scope; it forbids duplicate or broad shared CI and changes to PR333/main.
See the uploaded R3 S3 assignment, paragraphs 28, 143, 147 and 157–163. A
targeted own-branch wrapper is compatible with that restriction when no live
same-head relevant job is duplicated. This document does not authorize or
perform publication. Existing shared workflows are not dispatched.

## Python controls and review boundary

`test_kernel_qualify.py` uses the real unchanged R2 Python helper and entirely
synthetic temporary command logs/configs/archives. Its 15 tests cover exact
scope/root populations, wrapper origins, alias and primitive preservation,
changed argv/cwd/logs, wrong rejection codes and diagnostics, missing/repeated
fresh-target markers, disabled checker or added axiom, changed/corrupt/empty
archives, duplicate JSON and symlink evidence. It does not run Lean, a kernel,
Bubblewrap, a source verifier, or an alternate proof receipt phase.

Normal and optimized-mode results, exact executed argv, source digests and raw
logs are recorded in `PythonControls.json` and `controls.*.log`. YAML and embedded
shell/Python syntax are checked without executing workflow commands. These are
tooling controls, not theorem qualification evidence.

The actual7 author independently reviewed the adapter integration and found no
concrete interface defect. This agent independently reviewed the physical-map
candidate and actual7 driver source. The all-twist theta injection, restricted
image rank preservation, rational scale, exact theta-one range carrier and
`toMatrix` injectivity match the pinned APIs. No Lean elaboration claim follows
from that source review.
