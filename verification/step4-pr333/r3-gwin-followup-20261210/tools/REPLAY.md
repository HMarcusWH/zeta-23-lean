# Portable replay of named literal receiving theorems

`fresh_export_replay.py` orchestrates the existing Step 4 comparator, dependency
exporter, source-origin audit, and the pinned Lean 4.35.0 stock kernel. It contains
no replacement type checker or proof checker. All paths are command-line inputs;
the program has no workspace-specific path constants.

The procedure is deliberately narrow: one independent literal fixture, one or
more candidate/support modules, and an explicitly named finite set of theorem
roots. It supports the earlier residue-class contribution and the new
nonprincipal-character contribution without changing either source or fixture.

## What one successful run establishes

1. The source checkout is clean at the requested commit. The fixture has the
   declared digest, is byte-identical to an earlier ancestor freeze, and imports
   no candidate/project code. This procedure requires each actual root's
   candidate file to be absent at the fixture freeze; existing support files are
   permitted.
2. The independent fixture compiles before any candidate. The existing central
   comparator checks exact elaborated types, rigid universe arity, explicit versus
   implicit binders, and the named axiom population. Its positive and negative
   controls are reused unchanged. Optional domain controls must reach the
   intended exact-type rejection; missing modules or objects cannot pass them.
3. The unchanged `Step4Closure.lean` exports the actual roots' complete type,
   value, structural, and instance-reference channels. The unchanged central
   `audit_graph` checks closed dependencies, finite allowed project origins,
   allowed axioms, forbidden inputs, and the specification's required inputs.
4. Each receiving theorem has its proposition copied literally from the frozen
   fixture and its proof supplied by the actual named root. `leanexport` exports
   those named receiving theorems. A data inventory confirms that every actual
   root and receiving theorem occurs as a theorem with serialized type and proof
   value references, and that exported axioms belong to the central allowlist.
   This inventory does not interpret or validate proof expressions.
5. The official `leanchecker --from-export` replays that export with Lean's default
   kernel. The run requires its acceptance marker and successful exit status.

The resulting status is
`STOCK_EXACT_CLOSURE_NAMED_EXPORT_REPLAY_PASS`. It means a **narrow named-export
stock replay**. It is not a canonical full-import fresh pass, an alternate-kernel
check, an independent dependency rebuild, an independent repeat, an arithmetic
supplier admission, or acceptance of an original campaign unit. The output
records these distinctions explicitly.

Generated comparison consumers and controls use the tested module-aware header:
`module`, separate `public import Lean` and `meta import Lean`, paired
`public import M` and `import all M` for each directly imported candidate or
fixture module, and `public section`. The comparison and literal proposition
bodies remain byte-identical; `wrapper-headers.json` records both header forms
and their body digests. The combined spelling `public import all M` is invalid,
and `public meta import Lean` alone does not provide the ordinary declarations
required by the unchanged comparator.

This header transformation is limited to newly generated consumers and controls.
`Step4Closure.lean` and its full-body closure driver remain in the original legacy
import mode. Public-only imports can expose theorem types as axiom-shaped data;
they do not supply a full four-channel proof closure. The later official named
export continues to load private proof data and is checked separately.

## Inputs and specification

The source and central checker repositories may be different checkouts. Both
commits must be full lowercase commit hashes and equal their checkout's HEAD.
The source checkout must be clean. Imported central Python helper files and
`Step4Closure.lean` must match their pinned central commit byte for byte; the
script does not write bytecode into that checkout.

The JSON specification has this shape. Replace the source commit and source
digest placeholders with the final committed values. The candidate/module names
must be fully qualified because the unchanged central module planner requires
that form.

```json
{
  "schema": "STEP4_NAMED_EXPORT_REPLAY_SPEC_V1",
  "source_commit": "<40-character sealed source commit>",
  "central_commit": "9f62bf89b4e86adcdfea155c2322859bed000bdd",
  "scope": "gwin-fixed-modulus-character-bounds",
  "dependency_mode": "authenticated_cache",
  "cache_tool_sha256": "<64-character reviewed narrow_cache.py digest>",
  "dependency_bindings_sha256": "<64-character reviewed compressed binding-manifest digest>",
  "fixture": {
    "module": "CharacterBoundsExpected",
    "path": "verification/step4-pr333/r3-gwin-followup-20261210/CharacterBoundsExpected.lean",
    "freeze_commit": "880e0f7027a5b9404e715c8a3359d185e610c841",
    "sha256": "9e4fa68c4cc601130a2cfa604bca46c2943939a43fde731dbf8220c923140a61"
  },
  "modules": [
    {
      "module": "Zeta23.Step4Compression.Analytic.GWIN.FixedModulusCharacterBounds",
      "path": "Zeta23/Step4Compression/Analytic/GWIN/FixedModulusCharacterBounds.lean",
      "sha256": "<64-character final source digest>"
    }
  ],
  "roots": [
    {
      "root": "Zeta23.Step4Compression.Analytic.GWIN.nonprincipal_character_partial_sum_le",
      "module": "Zeta23.Step4Compression.Analytic.GWIN.FixedModulusCharacterBounds",
      "expected": "R3GWINFollowupExpected.characterPartialSumBound",
      "receiver": "ReplayCharacter.receiver_partial_sum"
    },
    {
      "root": "Zeta23.Step4Compression.Analytic.GWIN.nonprincipal_character_log_twist_le",
      "module": "Zeta23.Step4Compression.Analytic.GWIN.FixedModulusCharacterBounds",
      "expected": "R3GWINFollowupExpected.characterLogTwistBound",
      "receiver": "ReplayCharacter.receiver_log_twist"
    }
  ],
  "open_namespaces": ["Finset", "Real", "Filter"],
  "required_actual_inputs": [
    "MulChar.sum_eq_zero_of_ne_one",
    "DirichletCharacter.norm_le_one",
    "Finset.sum_range_by_parts",
    "Real.norm_exp_I_mul_ofReal_sub_one_le"
  ],
  "negative_controls": []
}
```

Fixture extraction accepts a self-contained literal block of the form
`def name : Prop :=`, ending at the next `def`, `end`, or end of file. It rejects
ambiguous matches. This is intentionally not a Lean source parser. Declarations
using other syntax need a separately frozen literal fixture in the supported
form, not a silently inferred replacement statement.

A domain negative control is an object containing `name`, `root`, and
`proposition`. Its `root` must be a requested actual root, and `proposition` is
the complete intentionally wrong literal proposition. For example, a control
for a theorem of `∀ P : Prop, P → P` can use `∀ P : Prop, P → False`.
The character-bound qualification uses removal of the nonprincipal hypothesis
and a negative majorant as its domain controls. Generic wrong-proposition,
extra-hypothesis, implicit-binder, and universe-arity controls run regardless.

## Runtime and dependency identities

`--runtime-receipt` is mandatory. Two existing receipt formats are supported and
are explicitly distinguished:

- `S4Q_PINNED_LEAN_RUNTIME_AUTHENTICATION_V1`: the unchanged central
  `validate_runtime` performs its canonical validation, including live member
  checks.
- `R2_GWIN_AUTHENTICATED_ARCHIVE_MANIFEST_RECHECK_V1`: the parent archive/member
  recheck receipt and adjacent `members.json` are bound by digest. The executed
  `lean`, `leanexport`, and `leanchecker` bytes are rechecked against that manifest.
  This run does not reclassify the receipt as canonical authentication or claim
  to have rehashed every runtime member. Supplemental checker/exporter source
  files, when present, are recorded and checked for stability without claiming
  that they are authenticated archive members.

For `dependency_mode: "authenticated_cache"`, supply all of
`--dependency-root`, `--dependency-receipt`, `--dependency-bindings`, and at least
one `--dependency-path`. The receipt must have status
`PINNED_CACHE_EXTRACTED_AND_BYTE_AUTHENTICATED` and identify the same destination.
The sibling `narrow_cache.py verify` rechecks every recorded object's bytes before
Lean runs; its count must match the receipt. The receipt and compressed binding
manifest are retained. Dependency search directories must lie under the declared
cache root. The exact cache verifier and compressed binding-manifest digests must
also match the reviewed `cache_tool_sha256` and `dependency_bindings_sha256`
specification fields before the verifier is executed; an equal object count alone
does not identify a manifest. See `CACHE.md` for acquisition and extraction.

For a proof that imports only the pinned Lean runtime, use
`dependency_mode: "none"` and omit every dependency argument. This is the mode
used for the small smoke test; it cannot silently pick up Mathlib cache objects.

## Invocation

The following variables denote paths chosen by the operator. They are not
special environment variables. Repeat `--dependency-path` for every required
package object directory, including dependencies such as Batteries and Aesop.

```sh
python3 "$replay_tools/fresh_export_replay.py" \
  --spec "$replay_spec" \
  --source "$replay_source" \
  --central "$replay_central" \
  --runtime "$replay_runtime" \
  --runtime-receipt "$replay_runtime_receipt" \
  --dependency-root "$replay_cache" \
  --dependency-receipt "$replay_cache_receipt" \
  --dependency-bindings "$replay_cache_bindings" \
  --dependency-path "$replay_cache/.lake/build/lib/lean" \
  --dependency-path "$replay_cache/.lake/packages/batteries/.lake/build/lib/lean" \
  --closure-memory-mb 4096 \
  --stage "$replay_stage" \
  --out "$replay_evidence/pass-a"
```

The displayed 4096 MB closure profile is the one that completed the actual
character-bound four-channel audit. Choose and record the appropriate explicit
profile for a different root; the CLI default remains 2048 MB.

`--cache-tool` can override the default sibling `narrow_cache.py` path. Its digest
must still match the reviewed specification and is recorded. The per-command
timeout defaults to 600 seconds. Ordinary Lean compilations use one thread and a
2048 MB memory limit. `--closure-memory-mb` controls only the legacy full-body
closure compilation and defaults to the existing 2048 MB profile. A larger value
is an explicit operator choice, recorded in inputs and command arguments; the
script never automatically escalates it. An explicitly selected 3072 MB legacy
closure attempt in the character lane also failed with `memory_exception`.
That larger limit did not establish a closure pass; this setting remains a
resource choice, separate from the proof checks. A later explicitly selected
4096 MB closure-only replay from retained source-bound objects succeeded in
25.598 seconds, with peak RSS 3,162,120 KiB. Its 18,460-declaration graph passed
all four channel checks (SHA-256
`9e968367df340014180350aa22cdb2273297ea960a341636ec72ec3276ec9eba`).
That result is a continuation from retained objects, not a fresh source repeat
or an independent dependency rebuild.
Progress is printed every 30 seconds while a command is running; a timeout cannot
count as a successful negative.

## Ownership, repetitions, and retained evidence

The stage must be new or carry the exact ownership marker for the same source
commit, central commit, specification bytes, and driver bytes. It must not overlap
a source, runtime, or dependency input. Only the stage's own generated project
objects and current closure-output file are removed. A manifest records the
deleted object names, sizes, and digests before each fresh source compilation.
The source checkout, central checker checkout, runtime, and cache are read-only.

The output directory must always be new. A second run needs a different output
directory. Reusing the same owned logical stage deletes and recompiles its
project objects; this supports a separate comparison of retained source,
object, graph, and export bytes. The closure driver's output path is fixed within
the stage so a new evidence directory does not change compiled source text.
Such a comparison is **same-stage clean recompilation reproducibility**, not a
canonical separate-stage independent repeat or an independent dependency rebuild.
This CLI deliberately does not emit a `REPEAT_PASS` verdict.

Retained evidence includes the specification and driver, literal receiving
propositions, all generated Lean sources, fixture/source/central/runtime/cache
bindings, compiler/control logs and exit statuses, four-channel closure and audit,
raw named export and its data inventory, fresh stock checker output, and compiled
project objects. `result.json` records completed gates and any failure reached
after command execution begins. Early input-validation failures exit nonzero and
must not be treated as a replay attempt that passed.

## Validation record

The tool is exercised on an isolated trivial theorem with a separately committed
literal fixture and a later candidate commit, using no external package objects.
Its test includes the central positive and negative controls, actual-root closure,
literal named export inventory, and stock `--from-export` replay. Record the
observed smoke result and driver digest alongside the tool; this README is not
itself a success receipt. Running the character-bound qualification remains a
separate operation at its final sealed source commit.
