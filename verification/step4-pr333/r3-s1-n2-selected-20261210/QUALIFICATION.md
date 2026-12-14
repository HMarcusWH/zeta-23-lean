# Selected-prime coefficient identities: qualification handoff

## Scope and current disposition

This proposal contains three actual `lambdaClass` coefficient identities. It
does not contain a selected-prime supplier, a new population predicate, the
finite higher-power counting bound, or a formally checked centered-tail bound.
The candidate was written after the independent literal fixture was committed.
Its mathematical statements and visible APIs received independent static
review. **Neither fixture nor candidate has been elaborated.**

The proposal is [SUPPLEMENTAL_ROOTS_PROPOSED.json](SUPPLEMENTAL_ROOTS_PROPOSED.json).
The unchanged central Round 2 validator still requires exactly **61 roots and
15 scopes**. This three-root file is deliberately a separate proposal, with a
different schema. Do not pass it off as an accepted central registry, append it
to the existing registry, or weaken that validator to execute it. The original
186 units, 136 expectation files, five registries and this lane's 15 owned
units retain their existing dispositions. No original root, including host
`S1.03`, is discharged; `proof_acceptance=false`,
`independent_supplier_admitted=false`, and `full_qualification=false`.

| Proposed ID | Candidate theorem suffix | Independent literal suffix |
|---|---|---|
| `R3-06.SELECTED.01` | `lambdaClass_unramified_even_power` | `UnramifiedEvenPowers` |
| `R3-06.SELECTED.02` | `lambdaClass_ramified_allowed_power` | `RamifiedAllowedPowers` |
| `R3-06.SELECTED.03` | `lambdaClass_allowed_prime_eq` | `ActualPrimeTerm` |

All candidate names start with
`Zeta23.Step4Compression.Weighted.S1.SelectedPrimePowerArithmetic.`;
all literal names start with
`Verification.Step4.R3S1N2ExpectedSelectedPrimePowers.`.

## Exact source and publication identities

| Object | Local commit | Published mirror | Tree |
|---|---|---|---|
| Fixture freeze | `61f70a556ee3117abb901f43ffe89a22eb7d71a7` | `34dcbe4c78f44c97eb3a7c867b7c2fc76094a761` | `f8aa8e078d489a7ad2069bc59f80ee726417020b` |
| Candidate | `494f0ff5f31d2a2fc7041dc9ce25a96e70c28b94` | `f5f935b4bb8f775dab15148e1909fd39af22128d` | `0afa554e4b56e7fd79a659541397d0da12aa13a6` |

The parent publication receipt reports exact local/mirror tree equality.
The isolated branch is `research/step4-r3-s1-n2-selected-20261210`; no main or
PR change is implied. The final metadata commit and tree are recorded in the
external delivery manifest and receipt. This source file cannot contain its own
final commit ID; the proposal records that binding explicitly.

| File | Bytes | SHA256 | Git blob |
|---|---:|---|---|
| `ExpectedSelectedPrimePowers.lean` | 2112 | `f43da723f70dc0e0959ef75acb5923475332cd3e56622cf77d9cc3163fd85b79` | `35067875ccb58134ed0f1ea9e1ccd9d4bd304262` |
| `SelectedPrimePowerArithmetic.lean` | 4750 | `9b2da69033a24834d26e5941d33e16abd929e79289c586a8b69a2c073a312f86` | `06590c91655ea2ec34a1fc1fa10e6c43eff47171` |

The first file is the fixture in this directory. The second is
`Zeta23/Step4Compression/Weighted/S1/SelectedPrimePowerArithmetic.lean`.
The fixture was authored during this investigation, not retrospectively
presented as a historical specification. Its internal namespace and bytes
must be preserved when copying it into a temporary verification module.

## What actually ran

External handback evidence retains
`followup/qualification/selected-prime-import-profile.json` and
`followup/qualification/selected-prime-static-review.json`. Their hashes are
listed in the proposal. These files are outside the governed source tree.

| Phase | Observed disposition |
|---|---|
| Source/fixture byte binding | Completed; source authentication only |
| Independent static review | Completed; no visible mathematical, binder or API mismatch found |
| Lean executable version | Exit 0: Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Actual import prerequisite | **BLOCKED**: workspace scan found no `PrimeError.olean`, `PolarLandau.olean` or `QuadFieldSplitting.olean` |
| Fixture and candidate compilation | **NOT RUN** |
| Named exports; exact type, rigid universes and binder checks | **NOT RUN** |
| Positive and four intended negative comparator controls | **NOT RUN** |
| Transitive axiom audit and complete four-channel closure | **NOT RUN** |
| Fresh repeat, alternate kernels and independent dependency rebuild | **NOT RUN** |

The read-only import inventory ran at fixture HEAD `61f70a55` with the candidate
still a working file. Its recorded candidate hash is exactly the later
committed hash. This is not a compiler receipt for either head. The scan's
exit code 1 means no matching object paths were found; it is not a Lean proof
failure. No build or cache mutation was performed in this follow-up. The old
finite-recurrence fixture timeout and other lanes' receipts do not qualify
these three declarations.

## Compiler epoch and actual dependency boundary

Use the existing **isolated compact verification epoch**:

- Lean `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, with its exact dependent
  packages and compatible objects.
- Compiler SHA256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`;
  selected runtime archive SHA256
  `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`.

The untouched root-project files instead name Lean `4.33.0-rc2` and Mathlib
`51e6992efd06126df61a496bebf8f49482a4e129`. Do not change those files or silently
treat them as the compact profile. Authenticate the separate stage's runtime,
effective source, package revisions, configuration and compatibility overlays
using the preserved compact preparation discipline. A version string, a clean
package Git checkout, or an existing cached object is insufficient by itself.

Both fixture and candidate directly import only
`Zeta23Arithmetic.New.Endgame.PrimeError`. Its actual chain includes
`PolarLandau`, `QuadFieldSplitting` and `QuadField`; there is no replacement
character or replacement `lambdaClass` in this proposal. Necessary source
symbols include `lambdaClass`, `chiK`, `chiK_cases`, `chiK_eq_legendreSym`,
`ArithmeticFunction.vonMangoldt.residueClass`, and the prime/power von Mangoldt
lemmas. The two private helpers are ordinary character algebra in the candidate.
Mathlib supplies `map_pow`, parity witnesses, casts, `ZMod` and logarithms.

The intended closure must resolve every edge in `type_refs`, `value_refs`,
`structural_refs` and `instance_refs`, including compiler-resolved private helper
names. Permit project origins only in the authenticated finite compiled import
cone plus this exact candidate module. A project namespace prefix is not an
allowlist. Check the per-root required actual inputs in the proposal; source
references to reducible abbreviations are separately listed and are not
presented as an already observed graph.

Only `propext`, `Classical.choice` and `Quot.sound` are allowed axioms.
Apply the unchanged analytic `checks.FORBIDDEN` policy and all explicit
additions in this proposal. They exclude the existing M48 hybrid, the old
CountRich and selected-prime supplier/closing roots, historical calibrations,
`sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler`. Every
`Zeta23.RHReference.*` origin is forbidden. Imports alone do not certify these
exclusions: the exported transitive graph must be checked. APVK, Family003,
an analytic upper bound, or an existing supplier must not be added as a new
hypothesis to make any of the three exact literals elaborate.

## Reproducible narrow handoff — commands below have not run

First establish a fresh authenticated compact stage and compile the actual
fixture prerequisites from their authenticated project source, in dependency
order, under one cache-writing owner. Preserve effective-source and overlay
receipts. Follow the existing `project_order`/build discipline in
`r2-integration-20261210/qualify.py`; do not invoke its registry-based stock
entry point with this unregistered scope. Cached external package objects
remain explicitly labelled cached. If the actual prerequisite is absent,
stop with a preparation blocker; do not strip imports or substitute a shim.

After those prerequisites exist, use a fresh directory outside the repository.
Set these absolute paths to the authenticated source checkout, compact stage,
compiler and genuine stage/package object search path:

```bash
export SELECTED_REPO=/absolute/path/to/source-checkout
export SELECTED_STAGE=/absolute/path/to/authenticated-compact-stage
export SELECTED_LEAN=/absolute/path/to/lean-4.35.0-linux/bin/lean
export SELECTED_STAGE_LEAN_PATH=/absolute/stage/objects:/absolute/package/objects
export SELECTED_WORK=/absolute/path/to/new-selected-check
```

Use the inherited consumer/comparator and controls directly, leaving all
registries and validator counts unchanged. The following preparation preserves
the literal bytes under the separate temporary module
`R3SelectedExpected.ExpectedSelectedPrimePowers` and emits named exact-type
exports in `R3SelectedProbe.ExactTypes`:

```python
import hashlib, importlib.util, json, os, pathlib, sys

repo = pathlib.Path(os.environ["SELECTED_REPO"]).resolve()
stage = pathlib.Path(os.environ["SELECTED_STAGE"]).resolve()
work = pathlib.Path(os.environ["SELECTED_WORK"]).resolve()
if work == repo or repo in work.parents or work.exists():
    raise RuntimeError("a new external output directory is required")
record = json.loads((repo / "verification/step4-pr333/"
    "r3-s1-n2-selected-20261210/SUPPLEMENTAL_ROOTS_PROPOSED.json").read_text())
for item in record["reused_helpers"]:
    if hashlib.sha256((repo / item["path"]).read_bytes()).hexdigest() != item["sha256"]:
        raise RuntimeError("inherited helper bytes differ")
path = repo / "verification/step4-pr333/r2-integration-20261210/generate_probes.py"
spec = importlib.util.spec_from_file_location("selected_probe_helpers", path)
probes = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probes)
checks = probes.load_comparator(repo)
sys.path.insert(0, str(repo / "verification/step4-pr333"))
from replay_successor import direct_elaboration_profile
profile = direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes())
work.mkdir()
def put(module, data):
    target = work / "source" / (module.replace(".", "/") + ".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
for item in record["fixtures"]:
    data = (repo / item["path"]).read_bytes()
    if hashlib.sha256(data).hexdigest() != item["identity"]["sha256"]:
        raise RuntimeError("literal fixture bytes differ")
    put(item["module"], data)
row = record["roots"][0]
data = (repo / row["source"]).read_bytes()
if hashlib.sha256(data).hexdigest() != row["source_identity"]["sha256"]:
    raise RuntimeError("candidate bytes differ")
put(row["module"], data)
text = probes.consumer(record["roots"], checks)
text += "\nnamespace Verification.Step4.R3S1N2SelectedChecked\n"
for row in record["roots"]:
    name = row["exact_type_export"].rsplit(".", 1)[1]
    text += f"theorem {name} : {row['expected']} := @{row['root']}\n"
text += "end Verification.Step4.R3S1N2SelectedChecked\n"
put("R3SelectedProbe.ExactTypes", text.encode())
for suffix, (text, diagnostic) in probes.control_sources(checks).items():
    put("R3SelectedProbe.Control" + suffix, text.encode())
(work / "profile.json").write_text(json.dumps(profile, indent=2) + "\n")
```

Before compilation, record the exact Git head/tree, all generated input hashes,
runtime/package/source receipts and the complete environment. Place fresh
objects before genuine dependencies on `LEAN_PATH`:

```bash
export LEAN_PATH="$SELECTED_WORK/objects:$SELECTED_STAGE_LEAN_PATH"
```

Compile in this order, using `--root="$SELECTED_WORK/source"` and separate
objects under `$SELECTED_WORK/objects`:

1. `R3SelectedExpected.ExpectedSelectedPrimePowers`.
2. `Zeta23.Step4Compression.Weighted.S1.SelectedPrimePowerArithmetic`.
3. `R3SelectedProbe.ControlPositive`, then the four negative controls below.
4. `R3SelectedProbe.ExactTypes`.

For example, after creating the corresponding output directory, the first
command is:

```bash
"$SELECTED_LEAN" --tstack=400000 -DmaxHeartbeats=800000 \
  --root="$SELECTED_WORK/source" \
  -o "$SELECTED_WORK/objects/R3SelectedExpected/ExpectedSelectedPrimePowers.olean" \
  "$SELECTED_WORK/source/R3SelectedExpected/ExpectedSelectedPrimePowers.lean"
```

These are the package arguments produced by the hash-checked compact profile
for the fixture, candidate and consumer paths. Generate arguments with the
existing `direct_elaboration_args` if scripting the sequence. Actual arithmetic
prerequisites have their own profile budget. Record stdout, stderr, exit code,
wall/resource limits and exact arguments for every process, immediately retaining
the produced `.olean` and all companion object variants. A timeout, signal,
missing object, unknown exit or empty unfinished log never counts as success.
Do not silently expand the resource profile after a failure.

The named exports, if the consumer compiles, are:

```text
Verification.Step4.R3S1N2SelectedChecked.unramifiedEvenPowers
Verification.Step4.R3S1N2SelectedChecked.ramifiedAllowedPowers
Verification.Step4.R3S1N2SelectedChecked.actualPrimeTerm
```

They retain the literal types; they are consumer aliases, not new arithmetic
roots or replacements for auditing the original candidate declarations.
The consumer also runs the unchanged rigid-universe/exact-type and binder
checks on all three original roots and prints their axiom reports.

## Acceptance conditions for a later run

Require exit 0 and the exact named marker/axiom population using
`checks.check_stock_log(log, roots)` for the consumer, and separately for
`R2ProbeControl.actual` in the inherited positive control. The inherited
controls retain that namespace even though their temporary module names have
the `R3SelectedProbe` prefix.

| Negative module suffix | Required rejection diagnostic |
|---|---|
| `ControlWrongProposition` | `M27 exact elaborated type mismatch` |
| `ControlExtraHypothesis` | `M27 exact elaborated type mismatch` |
| `ControlImplicitBinder` | `ANALYTIC binder signature mismatch` |
| `ControlUniverseArity` | `M27 rigid universe arity mismatch` |

Each negative must exit normally with **code 1**, reach its intended diagnostic,
and satisfy `checks.check_negative`. Enforce code 1 in addition to that parser's
nonzero check. A missing import or earlier elaboration failure is not an
intended rejection. Match named reports, not anonymous PASS counts.

After stock checking, export complete four-channel graphs rooted at the three
original theorems with their exact originating candidate module. Apply the
inherited analytic closure audit and every additional rule in the proposal;
retain graph bytes, source/object bindings and axiom reports. Extra roots,
unresolved edges, unapproved origins, forbidden suppliers, or omitted instance
dependencies block acceptance. A lexical scan cannot replace this phase.

A separate fresh repeat must use the same logical source/output paths and
compare retained fixture, candidate, consumer and closure artifacts. Alternate
checking must retain the existing sandbox/checker preflight, Nanoda and default
kernel results, plus the deliberately invalid export's forbidden-axiom
rejection. A preflight block remains a block; removing the sandbox is not a
successful alternate check. Independent dependency rebuilding is a separate
unperformed obligation even when cached-package stock checks succeed.

This handoff specifies later checks. It is not evidence that any of those
commands ran, that the three roots are formally accepted, or that a
selected-prime supplier, RH, C1 or Step 4 has been established.
