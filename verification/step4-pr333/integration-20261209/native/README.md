# Full mandatory native support qualification

This scope fills the coverage gap beyond `S5.00a` and `S5.00b`. It does not
activate the held independent supplier research or admit an RH terminal.

## Exact denominator

`scope.py` authenticates the unchanged CONTRACTS, CANDIDATES and
S504D_REAL_CONTRACT blobs, derives **46 mandatory units / 48 distinct roots**,
and rejects omissions, duplicate roots, changed epoch routing and supplier
entries. There are 36 S5 and 12 S5.P roots: **45 native + 3 generic**, all on
**Lean 4.33.0-rc2 / Mathlib 51e6992efd06126df61a496bebf8f49482a4e129**.
The executable S5.04d root is the existing `@v2-real` contract. The natural
exponent historical record remains `BLOCKED_NATURAL_EXPONENT`.

`--scope cofactor` is a separate **three-root supplemental** run. It preserves
the donor's independently authored literal fixture and adds rigid universe,
type and binder comparisons, all three extra-premise and implicit-binder
negative controls, fresh compilation of the actual `MertensBound` dependency,
and the same closure/repeat/alternate phases. These three roots do not enlarge
the original 48-root denominator.

## What the executable phases do

1. `inventory` is a source inventory only. It can run before sealing.
2. `prepare` requires the final sealed, clean source checkout and actual fixture
   ancestry. It creates a new detached host worktree and materializes each
   authenticated fixture. Original fixtures and registries are never edited.
3. `stock` requires an empty project output and exact pinned package sources.
   It compiles the complete imported project source cone into fresh controlled
   objects, then compares every root against its independently authored expected
   type with rigid universes and binder kinds. Actual axiom reports must be
   complete and unique. Positive and deliberately invalid comparator probes
   run before the mathematical root population; a missing import is not a
   successful negative control.
4. The stock phase exports the **complete four-channel kernel dependency graph
   for all roots**, with type, proof/value, structural and instance references.
   The preserved extractor rejects an unconditional stock RH theorem anywhere
   in the native closure. The independent graph consumer rejects open edges,
   wrong origins, extra nodes, duplicate records, forbidden axioms and every
   `Zeta23Arithmetic` origin. The exact root-module population is mandatory.
5. `alternate` authenticates the pinned Lean4Lean source and its host epoch. It
   generates a separate fresh-environment replay for **each selected root**.
   A valid and deliberately invalid serialized `ConstantInfo` proof payload
   pass through the same actual replay entry point first. The invalid payload
   must produce the expected type mismatch; setup failure cannot count as
   rejection. Missing, duplicate or wrong root pass reports fail the phase.
6. `compare` rehashes two complete directories, rechecks actual root reports
   and both graphs, and compares fresh objects. It explicitly distinguishes a
   same-cache project repeat from a clean dependency rebuild repeat.
7. `verify` is the fail-closed full support gate: it requires **two clean pinned
   dependency rebuilds, two authenticated release runtimes, two full root
   alternate replays, matching fresh objects/graphs and exact source bindings**.
   A successful comparison of inherited-cache runs does not satisfy this gate.
   Project admission and supplier promotion remain false even when all these
   formal support gates pass.

The original source-join replay, old workflows and their historical evidence
are unchanged. This central scope is additional verification coverage.

## Hosted execution recipe

Run from the final full checkout, with Python 3.13 and the unchanged source
history. Use a separate job/environment for each repeat. A stage is not a
shared cache: all destinations below must be absent when first created.

```bash
native=verification/step4-pr333/integration-20261209/native
python3 -B "$native/test_native.py"
python3 -O -B "$native/test_native.py"
python3 -B "$native/qualify.py" prepare \
  --repo "$GITHUB_WORKSPACE" --scope mandatory \
  --stage "$RUNNER_TEMP/native-stage" --out "$RUNNER_TEMP/native-receipt"
```

Install the official host runtime at a new private destination. The exact
archive pin comes from the official release API, observed on 9 December 2026:

- URL: `https://github.com/leanprover/lean4/releases/download/v4.33.0-rc2/lean-4.33.0-rc2-linux.tar.zst`
- Bytes: `574905502`
- SHA-256: `48010c7d6264dc992574e9b0e09ece1f9c648e8f5106066b2cdb6834a6a60a6c`

```bash
archive="$RUNNER_TEMP/lean-4.33.0-rc2-linux.tar.zst"
curl --fail --location --retry 3 --output "$archive" \
  https://github.com/leanprover/lean4/releases/download/v4.33.0-rc2/lean-4.33.0-rc2-linux.tar.zst
printf '%s  %s\n' 48010c7d6264dc992574e9b0e09ece1f9c648e8f5106066b2cdb6834a6a60a6c "$archive" | sha256sum --check
tar --zstd -xf "$archive" -C "$RUNNER_TEMP"
export PATH="$RUNNER_TEMP/lean-4.33.0-rc2-linux/bin:$PATH"
python3 -m pip install zstandard
python3 -B "$native/authenticate_runtime.py" \
  --archive "$archive" --installed-root "$RUNNER_TEMP/lean-4.33.0-rc2-linux" \
  --out "$RUNNER_TEMP/native-runtime-authentication"
```

Runtime authentication streams the full pinned archive and compares every
selected executable, shared library and Lean object with the installed bytes,
including symlink targets and an exact selected inventory. The preserved S4Q
comparison primitives are reused under a separately named host profile; their
source and old receipts remain unchanged. The stock runner rehashes the
runtime members before compiling. External system libraries remain outside
this runtime profile, and sandbox setup remains a separate environment gate.

Fetch exact dependency **sources**, without changing the manifest:

```bash
python3 -B "$native/fetch_dependencies.py" \
  --stage "$RUNNER_TEMP/native-stage" \
  --out "$RUNNER_TEMP/native-receipt/dependency-sources.json"
python3 -B "$native/qualify.py" stock \
  --repo "$GITHUB_WORKSPACE" --scope mandatory \
  --stage "$RUNNER_TEMP/native-stage" --out "$RUNNER_TEMP/native-receipt" \
  --runtime-receipt "$RUNNER_TEMP/native-runtime-authentication/runtime-receipt.json" \
  --rebuild-dependencies
```

`--rebuild-dependencies` refuses an existing dependency `.olean`; it never
resets or removes a cache. It builds Mathlib on those exact sources. Omitting
this option permits an explicitly provisional inherited-cache stock/closure
run, whose receipt cannot pass `verify`. This is a material resource choice:
the clean dependency rebuild and the complete native import cone can take
substantial time and storage. Do not silently substitute a cache repeat.

Prepare the alternate checker and its exact Batteries source in another
private checkout. The `alternate` phase requires absent checker and Batteries
objects and builds the actual Replay module itself using the same authenticated
runtime. Preserve the environment's original sandbox restrictions:

```bash
checker="$RUNNER_TEMP/native-lean4lean"
git init -q "$checker"
git -C "$checker" fetch --depth=1 https://github.com/digama0/lean4lean.git \
  5518bf83860bab48e8d53f1f447cdd6c50c30c3f
git -C "$checker" checkout --detach FETCH_HEAD
batteries="$checker/.lake/packages/batteries"
mkdir -p "$checker/.lake/packages"
git init -q "$batteries"
git -C "$batteries" fetch --depth=1 https://github.com/leanprover-community/batteries.git \
  76e1c118b0700b4ceafe99532e887d6431625e1a
git -C "$batteries" checkout --detach FETCH_HEAD
python3 -B "$native/qualify.py" alternate \
  --repo "$GITHUB_WORKSPACE" --scope mandatory \
  --stage "$RUNNER_TEMP/native-stage" --out "$RUNNER_TEMP/native-receipt" \
  --checker "$checker"
```

The driver additionally checks checker tree
`f6dc8afe8c916c03f89fe94a4ae7150da28f9e37`, Replay source blob
`c311f8b6218e4b06f90c341b4a5c918ee6a49cfa`, and Batteries pin
`76e1c118b0700b4ceafe99532e887d6431625e1a`. It checks actual package sources,
records the successful clean checker build, and rehashes both checker and
stock dependency objects around the actual root replay. Source authentication
and a checker build alone do not count as an alternate proof replay.

After downloading two full result directories into a source-bound aggregation
job:

```bash
python3 -B "$native/qualify.py" compare --repo "$GITHUB_WORKSPACE" \
  --out "$RUNNER_TEMP/native-a" --second "$RUNNER_TEMP/native-b" \
  --stage "$RUNNER_TEMP/native-comparison.json"
python3 -B "$native/qualify.py" verify --repo "$GITHUB_WORKSPACE" \
  --out "$RUNNER_TEMP/native-a" --second "$RUNNER_TEMP/native-b" \
  --stage "$RUNNER_TEMP/native-full-gate.json"
```

The comparison's `--stage` argument names its new JSON output; it does not
point to a compilation worktree in these two modes.

Repeat the same pipeline with `--scope cofactor` in separate stage/receipt
paths. Also run `--scope s1-generic` in separate paths for the one original
S1.03 host root `countRich_not_subset_power_saving`, against the unchanged
`Step4PR333Expected.Generic.S103Select` fixture. This scope uses the same
stock/type/binder/axiom/closure/repeat/alternate gates and is separate from
the 46-unit/48-root mandatory native population. Keep all three denominators
visible in the aggregate: mandatory 48, cofactor 3, S1 host 1.

Every host stage rejects inherited `LEAN_PATH` and tracked source or Lake
configuration edits. Full repeat verification rechecks dependency inventories,
the absent-object prebuild record and actual successful `lake build Mathlib`
command. A provenance label alone cannot establish an independent rebuild.

## Evidence to retain

Upload each entire receipt directory, including `inputs.json`, source-scope
receipt, full stage inventory, `compiled-modules.json`, fresh `objects/`,
`commands.json`, all command logs, all generated probes, complete
`dependency-closure.jsonl`, `closure.json`, `dependency-objects.json`, and
`receipt.json`, `dependency-before-build.json`, checker prebuild/object manifests,
and the copied `runtime-authentication/` receipt plus complete member manifest.
The stock phase retains and validates these authentication artifacts inside
its own output directory; an external authentication directory is optional
additional evidence. Offline comparison rehashes these retained artifacts;
it does not claim another execution on the original host.
The release archive and the complete package source checkouts need not be
included in the artifact after their exact digests and sources are retained.
Keep failed/interrupted directories as failure evidence, with their actual
exit codes. No execution result should be appended to the already sealed
repository tree without a new reviewed seal.

## Implementation verification versus proof results

The Python tests exercise complete root coverage, real-exponent routing,
held-supplier exclusion, root-report multiset checks, forbidden-axiom reports,
alternate-control requirements and eight graph mutations. They do not prove
an S5 theorem. A compact-epoch smoke check of the Lean-only comparator code, if
performed, remains a checker compatibility diagnostic, never host-root proof
qualification. Actual proof results are emitted only by the concrete phased
commands above.

## Recovered November research

Three additional scopes exercise 42 archived statements and one new join.
All use the pinned host, two fresh builds, literal type and binder comparison,
closure analysis and alternate replay. The 46 mandatory units and 48 mandatory
roots stay fixed. The expectations were reconstructed after the original
research. Each expectation file was pinned in a separate ancestor before the
candidate files entered the branch.

| Scope | Roots | Coverage |
| --- | ---: | --- |
| `local-filters` | 30 | Smooth-divisor inversion, rough squarefree balance, conditioned products on native survivor cells, ratio separation, sparse interactions and sharp signed moment cost |
| `gevrey-strip` | 11 | Complex sinc strip bounds and factorial decay for the original density transform |
| `signed-comparison` | 2 | Conditional implications from subexponential comparator growth and cofinal nonpositive signed excess on the same windows |

The Möbius join expresses the existing real `roughMobius` as a cast of the
integer smooth-divisor sum, including at zero. The family reweighting retains
the label multiplier. The signed comparison supplies neither of its two
analytic hypotheses. In particular a bounded Chebyshev test on a finite
collection does not establish a cofinal sign condition on window energies.

The source repair manifest records original and adapted digests. Three sibling
imports are fully qualified. The Möbius module also imports the existing mask
definitions and appends the real-valued join. Historical evidence applies
only to the original bytes. The finite Python tests independently invert the
divisor sums and check rational moment examples. They cannot admit a proof.
