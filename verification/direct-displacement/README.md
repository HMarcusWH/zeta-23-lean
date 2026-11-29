# Direct displacement verification

This profile checks
`Zeta23.RHReference.riemannHypothesis_direct_displacement`
using the shared, pinned [direct-window verification runtime](../direct-arithmetic-window/README.md).
Its mathematical contract is described in
[the route document](../../docs/direct-displacement.md).

Select this profile explicitly with `--route displacement`. Omitting the
selector retains the existing direct-window spectral profile. Route selection
is a closed choice between reviewed profiles; it cannot load arbitrary caller
paths or weaken a root, axiom, checker, or source policy.

Proof-route selection and candidate source scope are separate. The authenticated
source-history dispatcher chooses the current source policy for either profile,
so an old spectral regression on a displacement descendant validates that
descendant's exact inventory while retaining the old theorem roots and checker
configuration. Historical source validators are replayed on their pinned trees.

**Status:** implementation candidate. Full acceptance is a fresh
`DIRECT_DISPLACEMENT_ACCEPTANCE_V1` receipt bound to one source head/tree,
route manifest, source/compiler pins, run/attempt, and export. A native build,
an old spectral receipt, or a successful checker preflight alone does not
certify the unconditional theorem.

## Shared pins, separate theorem roots

The profile reuses the original source commit, Lean `4.33.1`, pinned Mathlib,
27-module ownership map, compatibility policy, `lean4export`, and official
Lean `4.36.0` judge recorded in
[`SOURCE_LOCK.json`](../direct-arithmetic-window/SOURCE_LOCK.json).
It does not change the repository's default epoch or historical strict verifier.
The source compiler, Lean default kernel, Lean paranoid kernel, and Nanoda
retain their existing roles. Exactly `propext`, `Classical.choice`, and
`Quot.sound` are permitted logical axioms.

The new files bind distinct responsibilities:

| File | Responsibility |
| --- | --- |
| [`ROUTE.json`](ROUTE.json) | Closed route identity, entry modules, roots, and comparator inputs. |
| [`ROOTS.json`](ROOTS.json) | Required and forbidden declaration dependencies. |
| [`ExpectedNative.lean`](ExpectedNative.lean) | Exact conditional theorem types. |
| [`AuditNative.lean`](AuditNative.lean) | Native conditional root and normalization dependency audits. |
| [`Expected.lean`](Expected.lean) | Exact unconditional Mathlib RH statement. |
| [`AuditTerminal.lean`](AuditTerminal.lean) | Full terminal proof closure and origin checks. |
| [`comparator/DirectDisplacementChallenge.lean`](comparator/DirectDisplacementChallenge.lean) | Separately built, Mathlib-only trusted statement. |
| [`comparator/DirectDisplacementSolution.lean`](comparator/DirectDisplacementSolution.lean) | Exact new theorem submitted to the judge. |
| [`comparator/config.json`](comparator/config.json) | Same three required kernels, new theorem names. |

The shared supplier audit is retained. It excludes native consumers and original
completed zero-exclusion endpoints. The new terminal requires the actual
arithmetic supplier, principal normalization, original-to-native source identity,
window integration, and displacement-growth closure. Its declaration closure
must exclude the compact fixed-strip/Perron terminal, C1 closure, both-parity
comparison, generated-pair consumer, and completed original RH/GRH endpoints.

Auditing types and proof values is essential: a broad module can import an
unrelated endpoint without the chosen theorem depending on it. An import scan
is not the required declaration-dependency audit. Non-root declarations whose
types are definitionally stock RH are rejected; inspect the audited source cut
for other logically equivalent formulations as well.

## Native development and regression

Use a clean committed source for qualification and external output directories.
The native scope builds the principal normalization and the four new conditional
roots without the large unconditional arithmetic supplier. A development stage
using `--allow-dirty` remains explicitly nonqualifying.

```bash
set -euo pipefail
DD_REPO="$PWD"
DD_WORK="/absolute/path/to/fresh/direct-displacement-run"
DD_SHARED="verification/direct-arithmetic-window"
export DIRECT_WINDOW_RUN_ID="direct-displacement-unique-local-run"
export DIRECT_WINDOW_RUN_ATTEMPT=1
mkdir -p "$DD_WORK"
bash "$DD_SHARED/acquire.sh" "$DD_WORK/original"
python3 -B "$DD_SHARED/stage.py" --route displacement \
  --repo "$DD_REPO" --original "$DD_WORK/original" \
  --stage "$DD_WORK/native" --receipt "$DD_WORK/native-source.json" \
  --head "$(git rev-parse HEAD)" --scope native
```

Fetch only the official pinned Mathlib cache and prepare dependency metadata
using the procedure in the shared guide. Then run the selected native consumer:

```bash
export MATHLIB_CACHE_GET_URL="https://cache.mathlib.org/mathlib4"
export LAKE_ARTIFACT_CACHE=false
(cd "$DD_WORK/native" && lake exe mathlib/cache get)
DD_SOURCE_PREFIX=$(elan run leanprover/lean4:v4.33.1 lean --print-prefix)
python3 -B "$DD_SHARED/run.py" prepare-dependencies --route displacement \
  --stage "$DD_WORK/native" --source "$DD_WORK/native-source.json" \
  --source-prefix "$DD_SOURCE_PREFIX" --jobs 2 \
  --out "$DD_WORK/native-dependencies"
python3 -B "$DD_SHARED/run.py" native-frontier --route displacement \
  --repo "$DD_REPO" --stage "$DD_WORK/native" \
  --source "$DD_WORK/native-source.json" --source-prefix "$DD_SOURCE_PREFIX" \
  --jobs 2 --out "$DD_WORK/native-evidence/native-frontier"
```

The hosted workflow also creates a separate stage with the selector omitted
and runs the existing spectral native frontier. That regression checks the
unchanged C1/generated-pair consumer under the shared runtime. Its artifact is
named separately and is not part of the displacement acceptance aggregate.

The shared Python controls run in normal and optimized Python. They include
rejection of a mixed profile/receipt, a removed required root, and altered
route/checker identity, in addition to the existing source, audit, and invalid
proof controls. A rejected fixture must have its intended diagnostic; a failure
to build the fixture environment is not a successful negative test.

## Full qualification

The hosted entry point is
[direct-displacement-review.yml](../../.github/workflows/direct-displacement-review.yml).
It runs source/canonical checks, native checks, spectral regression, and checker
preflight on hosted Linux. The full supplier/export run uses a provisioned large
Linux runner. Before merge, its exact same-repository branch is
`research/direct-displacement-20261128`, with label
`direct-displacement-full-verification`. Workflow dispatch also supports an
explicit full run and reviewed runner labels.

Full qualification uses a fresh `--scope terminal --route displacement` stage.
Retain the shared resource pilot, isolation, read-only source/compiler/dependency
mounts, hidden home directories, no-network proof build, separately prepared
Mathlib-only challenge, and fresh solution export. The default guard remains
192 GiB available memory and 300 GiB disk; it is an operational guard, not a
measurement of the new proof's actual minimum requirements.

All eight required phases use `--route displacement`:

1. `source-lock` authenticates the candidate and source staging.
2. `checker-preflight` accepts a clean small proof and rejects malformed cases.
3. `supplier-frontier` builds and audits the complete arithmetic supplier.
4. `native-frontier` builds and audits the conditional displacement consumer.
5. `common-terminal` builds and audits the exact unconditional terminal.
6. `independent-replay` exports afresh and requires the configured three kernels.
7. `alternate-checker` authenticates the same Nanoda invocation and export.
8. `check-generated` verifies the canonical generated products.

The alternate-checker phase records the separate kernel result in the same
judge invocation; it does not claim an additional independent execution.
Large exports are stored outside the small evidence artifact, with their actual
location and hash bound into the receipt.

```bash
python3 -B "$DD_SHARED/evidence.py" aggregate "$DD_WORK/evidence" \
  --route displacement --output "$DD_WORK/evidence/acceptance.json"
```

The aggregate rejects missing, skipped, canceled, failed, stale, mixed-route,
mixed-head, or mixed-run evidence. Only the aggregate writes full acceptance.
The separate spectral regression is a required review check, not a ninth phase
substituted for the new terminal's requirements.

## Source policy and canonical products

The successor
[`DIRECT_DISPLACEMENT_SCOPE.json`](../../research/RHRC/integration/documentation_combined/DIRECT_DISPLACEMENT_SCOPE.json)
authenticates an exact addition/edit inventory over direct-window commit
`55e4ec2e47683814e0938fd52ac051d49a298020`. The parent source policy and proof
files are preserved. The child has explicit file classes and standalone module
roles; source discovery does not promote a claim.

The workflow's canonical-refresh job builds the default-epoch exporters, runs
the existing producer and checker, and uploads a binary patch containing only
the immutable 77 active product paths. It never edits a generated file by hand
or publishes a source change. Apply the checked patch, commit it, and rerun the
affected checks on that exact head before accepting the new terminal. The four
frozen historical products retain their bytes.

Prior receipts retain their original source and route scopes. This profile
shortens the terminal deduction; it does not replace the full machine or change
the attribution of its arithmetic and conditional Landau analysis.
