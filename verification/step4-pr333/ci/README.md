# Build planning and offline inspection

Run these commands from the repository root with Python 3.12 or later. Store
reports outside the checkout so they do not change the source under review.

## Observe a change

```sh
python3 -B verification/step4-pr333/ci/build_plan.py \
  --base "$(git rev-parse origin/main)" --head "$(git rev-parse HEAD)" > /tmp/build-plan.json
python3 -B verification/step4-pr333/ci/test_ci.py
python3 -O -B verification/step4-pr333/ci/test_ci.py
```

The observation compares both committed trees, including deleted paths and
both sides of renames. It lists potential Lean consumers from textual imports,
canonical product families, source contract blob IDs and numerical workflow
candidates. Comments can produce extra consumers. Staged renames, generated
modules and parser-dependent Lean syntax still require the real build. Shared
configuration, unknown paths and incomplete input data recommend a full build.
No observation can skip jobs, promote claims, authorize publication or
substitute for independent checks. Compare its candidates to the full CI jobs
and artifact inventory at the same head before changing any gating policy.

The separate Permansson check scans for forbidden declarations first. A PR
can report unchanged inputs only when the checked merge has the exact base
and head as its two parents, both reviewed Lean files match their digests,
and the complete Git diff preserves their input boundary. Changes to the
Lake files or toolchain require Lean. After changing either Lean file, review
the complete import closure before renewing the digests in `permansson.py`.
Manual dispatch always runs the target.

## Inspect entry points

```sh
python3 -B verification/step4-pr333/ci/workflow_matrix.py inventory > /tmp/workflows.json
python3 -O -B verification/step4-pr333/ci/workflow_matrix.py inventory --check /tmp/workflows.json
```

Only `inventory` needs optional PyYAML 6. Pass `--source FULL_COMMIT_SHA`
to inspect a historical revision. The JSON preserves trigger filters, job
dependencies, runner and strategy declarations, checkout refs, setup action
versions, repository pins, artifact selectors and output paths. Conditional
expressions remain unevaluated. Match each shell step by its position and
digest, then read the script at the recorded revision for any additional
source, toolchain, consent and publication requirements.

## Optional reviewed evidence preflight

Before installing a toolchain, compare an externally trusted expected manifest
with a supplied receipt and the staged files in a separate directory.

```sh
python3 -B verification/step4-pr333/ci/workflow_matrix.py preflight \
  /tmp/expected.json /tmp/receipt.json /tmp/evidence
```

Both JSON objects must agree on exactly these fields.

| Field | Value |
| --- | --- |
| `workflow`, `job` | Nonempty strings naming the reviewed workflow and job |
| `source_sha` | Full lowercase 40-digit Git commit ID |
| `run_id`, `run_attempt` | Positive integers |
| `review` | `approved` |
| `files` | Nonempty mapping of relative POSIX paths to lowercase SHA-256 digests |

The command rejects duplicate fields, symlinks, extra files and missing
evidence. The result establishes local byte agreement only. Authenticate the
expected manifest, identities, external review, permissions and exact attempt
using the original workflow's own checks. Keep release and proof decisions
separate.
