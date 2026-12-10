# Reproducible narrow cache acquisition

`narrow_cache.py` acquires official cache archives for explicitly named modules,
extracts only Lean library artifacts and traces, and authenticates every retained
file. It never writes to the pinned Mathlib checkout or a supplied read-only peer.
It does not run `lake update`, change package pins, or infer proof acceptance from
cache presence. Cached dependency authentication remains separate from an
independent rebuild of those dependencies from source.

## Required inputs

Use the reviewed compiler and package epoch:

| Input | Pin in this replay |
| --- | --- |
| Lean | `leanprover/lean4:v4.35.0`, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Lean executable SHA-256 | `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38` |
| leantar executable SHA-256 | `06d613dffd2a6fd996b095bfd835c2bb720886f9eb7e13ed2adddd7df4507bf3` |

Authenticate the complete runtime separately. The executable digests above bind
the commands actually invoked; they are not substitutes for the runtime member
manifest and its revalidation. The `acquire` operation also checks the Mathlib
Git revision, relevant tracked source cleanliness, and each Git package revision
against the committed `lake-manifest.json`. Its receipt records the exact cache
executable digest, manifest, packages, requested roots, environment and command.

Create a UTF-8 file containing one module name per line. Obtain names from the
actual pinned source import cone, not from guessed file basenames. For the new
character estimates, the two additional direct roots were:

```text
Mathlib.NumberTheory.DirichletCharacter.Bounds
Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
```

The Family003 acquisition used 275 distinct direct Mathlib roots from its
authenticated 2,943-module external source cone, including the two roots above.
The official cache tool resolves their transitive imports and auxiliary packages.
The exact root list accompanies the evidence. A source-header inventory is a
preparation input, not a proof-dependency graph.

That 275-root list covers the external proof cone. The unchanged Family003
literal fixtures also depend on project sources whose headers contain
`import Mathlib`. For the complete fixture-first schedule, use a root file
containing the single line `Mathlib`, then the same `acquire` operation below.
The umbrella import is present in the authenticated canonical assembly; it must
not be silently replaced by the smaller external-only list or a module-mode
override.

## Download without altering the package checkout

All path arguments below are worker-owned absolute paths or explicitly read-only
inputs. Use a new evidence directory for every attempt. Keep the executable
itself from the authenticated pinned package; do not silently rebuild it with a
different compiler.

```bash
python -B narrow_cache.py acquire \
  --source /path/to/pinned-mathlib \
  --source-commit 56a005855ea17e0b0958f73ec801ae140b0a1679 \
  --runtime /path/to/authenticated-lean-4.35.0-linux \
  --lean-sha256 bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38 \
  --modules /path/to/worker/module-roots.txt \
  --archives /path/to/worker/cache-archives \
  --evidence /path/to/worker/evidence/download-01
```

Internally this invokes the official cache executable with
`--repo=leanprover-community/mathlib4 get-`. The `get-` operation downloads
archives without unpacking them. Crucially, a direct invocation needs the
authenticated source paths in `LEAN_SRC_PATH`: Mathlib, each manifest package,
and the runtime's `src/lean`. Omitting that environment produced a recorded
`unknown module prefix 'Mathlib'` failure in this follow-up. `LEAN_PATH` denotes
compiled objects and does not replace `LEAN_SRC_PATH` for cache source hashing.

The tool sets a task-specific `MATHLIB_CACHE_DIR` and prepends the pinned compiler
directory to the inherited `PATH`. It never repurposes `HOME` or `CODEX_HOME`.
The receipt records the exact source-search path. A nonzero exit is retained as
a download failure; it cannot produce an extraction or proof-pass claim.

## Extract and authenticate with bounded scratch use

```bash
python -B narrow_cache.py extract \
  --leantar /path/to/authenticated-lean-4.35.0-linux/bin/leantar \
  --leantar-sha256 06d613dffd2a6fd996b095bfd835c2bb720886f9eb7e13ed2adddd7df4507bf3 \
  --archives /path/to/worker/cache-archives \
  --destination /path/to/worker/dependencies \
  --work /path/to/worker/unpack \
  --peer /path/to/read-only-pinned-mathlib \
  --evidence /path/to/worker/evidence/extract-01 \
  --delete-archives
```

`--peer` is optional and repeatable. A matching path in a peer is not sufficient:
size and SHA-256 must equal the newly extracted official archive bytes before a
file symlink is created. Existing destination files must likewise be identical;
an overlap mismatch fails rather than overwriting either side. Directory symlinks
in the destination and symlinks in an extracted archive are rejected.

Extraction is serial, with a new temporary directory for each archive. The default
free-space reserve is 64 MiB. The retained set includes `.olean`, private/server
object facets, `.ilean`, `.ir`, signatures, hashes, and traces under the Lean
library layout. Native C/object products outside that layout are omitted because
this procedure drives direct Lean elaboration and named-export replay, not native
executable compilation. The original archive digest is recorded before omission.

`--delete-archives` deletes only the explicitly supplied downloaded archives,
after successful extraction and recording their retained-file bindings. It is an
optional space-saving choice. This run used it to avoid a full second archive
copy. It does not remove any peer file. A failure leaves an `INCOMPLETE` receipt
and all completed compressed binding records. Resume a remaining archive set in
a new evidence directory; retain every prior receipt and verify their union.

The evidence directory contains:

- `inputs.json`: invocation identities, reserve and explicit non-proof status.
- `archive-bindings.jsonl.gz`: archive path, size, SHA-256 and retained-file count.
- `object-bindings.jsonl.gz`: relative path, size, SHA-256, containing archive,
  storage mode and any peer target for every retained object, including overlaps.
- `leantar.log`: raw unpacker output.
- `receipt.json`: actual exit disposition, counts, elapsed time and storage totals.

## Revalidate before proof replay

```bash
python -B narrow_cache.py verify \
  --bindings /path/to/worker/evidence/extract-01/object-bindings.jsonl.gz \
  --destination /path/to/worker/dependencies
```

The command rereads and hashes every bound object, following an authenticated
file symlink when one was used. Record its stdout and exit code with the proof
run. For direct Lean calls, construct `LEAN_PATH` from the worker's fresh project
object directory, then `dependencies/.lake/build/lib/lean`, then each auxiliary
package's `dependencies/.lake/packages/*/.lake/build/lib/lean`. Never include
unreviewed or stale project outputs in that path.

Use `fresh_export_replay.py` and `REPLAY.md` for the separate source, fixture,
literal-type, axiom, closure and named-export checks. Cache acquisition itself
does not validate a theorem or discharge a central policy gate.

## Actual execution evidence

The complete 275-root acquisition downloaded 4,143 archives totaling 242,379,229
bytes. Extraction authenticated 53,859 retained Lean artifacts, including 37,011
already identical objects, and added 1,077,283,915 bytes. All 53,859 bindings then
passed a complete revalidation. The new extractor was the program used for that
actual extraction, not a later untested transcription.

The portable `acquire` CLI was separately exercised on the two character-bound
roots. It downloaded 2,288 archives totaling 146,734,754 bytes. Every archive's
size and SHA-256 matched the earlier authenticated extraction record before its
temporary duplicate was removed. Thus download portability and archive identity
were tested without repeating an unnecessary second unpack of identical data.

These are official cache byte-authentication results. They are not independent
source compilation of Mathlib, Family003 proof acceptance, an alternate kernel
run, or scientific admission.

### Complete Family003 fixture requirement

The later `Mathlib` umbrella acquisition downloaded 9,031 archives totaling
455,355,304 bytes. All 4,143 overlaps matched the earlier archives exactly;
the additional set contained 4,888 archives and 212,976,075 bytes.

The complete union was restored and revalidated: **117,403 retained artifacts,
6,438,100,357 bytes**. Additional extraction stopped cleanly at its declared
storage reserve after 4,091 archives. Only owned, byte-verified files were
relocated; the remaining 797 archives were extracted in a new evidence
directory. The original `INCOMPLETE` receipt remains unchanged. The union of
the three binding records was checked for exact archive coverage and every
retained object's bytes were rechecked before the Family003 source build.

The actual first fixture-dependency build then hit its 300-second watchdog under
the explicit `-M4096` profile, with an empty log and no output object. None of
the six target checks was reached. Cache restoration therefore resolves the
missing-object obstacle, including GaussSum, while Family003 qualification
remains incomplete. The handback contains the complete command and resource
samples. No compiler-memory requirement can be inferred from cache file size
alone, and Lean's `-M` option is not a hard process-RSS ceiling.
