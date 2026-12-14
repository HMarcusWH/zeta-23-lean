# Round 8 native foundations verification

This is a separate, narrow verification scope for the new native foundation
modules and independently authored expected-statement consumers. It does not
change or invoke the inherited 186-unit proof qualification campaign.

Every result is labeled `LOCAL_OR_CI_NATIVE_FOUNDATIONS_ONLY`. A successful
run establishes that the registered source and consumers were compiled with
the recorded host runtime, and that the registered roots have only the
permitted standard axioms. Dependency objects may be cached. No two-rebuild,
alternate-kernel, source-epoch admission, work-package closure, Step 4, or RH
claim follows from this runner.

## Registry and independent consumers

`FOUNDATIONS_REGISTRY.json` is authored separately from the candidate proof
bodies and this driver. The driver never generates or refreshes it, and never
writes an expected consumer. The registry freezes source and fixture hashes,
the baseline commit, and the exact theorem denominator. Its shape is:

```json
{
  "schema": "ROUND8_NATIVE_FOUNDATIONS_REGISTRY_V1",
  "baseline": "FULL_40_HEX_BASELINE_COMMIT",
  "lean": "leanprover/lean4:v4.33.0-rc2",
  "mathlib": "51e6992efd06126df61a496bebf8f49482a4e129",
  "proof_acceptance": false,
  "closed_work_packages": [],
  "modules": [{"path": "Zeta23/Step4Compression/Native/EXACT_MODULE.lean", "sha256": "FROZEN_DIGEST"}],
  "fixtures": [{"path": "verification/round8-native-20261214/Round8SourceExpected.lean", "sha256": "FROZEN_DIGEST"}],
  "roots": [{"name": "Zeta23.Step4Compression.Native.FULL_ROOT", "source": "REGISTERED_MODULE_PATH", "fixture": "REGISTERED_FIXTURE_PATH"}]
}
```

This is a schema illustration, not an accepted registry. The selected source
paths must belong to the explicit reviewed foundation allowlist in the driver.
The module/root count comes from the actual registry. Every selected module
and fixture must be represented by a root; all project imports must stay
inside the selected module set; the source import graph must be acyclic.

The expected consumers also check literal definitions where a theorem type
alone would permit replacing an actual construction with a surrogate. Their
independent authorship and mathematical adequacy require review; compilation
alone does not establish that historical provenance. The driver authenticates
their reviewed bytes and compiles them unchanged.

## Checks and evidence

Preparation checks the explicit baseline against Git history, preserves the
baseline bytes of `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`,
and checks the preserved runtime/dependency helper sources against that
baseline. A local source overlay is permitted, but is recorded as
`HASH_BOUND_LOCAL_SOURCE_ONLY`. CI requires a clean committed checkout.

The source guard rejects active `sorry`, `admit`, custom axiom declarations,
unsafe/metaprogramming trust shortcuts, unregistered project imports, and
unsupported import syntax. Nested Lean comments and strings are masked before
the guard runs. The exact read-only `#print axioms ROOT` command is permitted.

The execution then:

1. Revalidates the authenticated runtime receipt against the actual installed
   bytes through the unchanged host validator, when a receipt is supplied.
   CI requires that receipt. The optional version/hash-only local mode is
   explicitly recorded as weaker runtime evidence.
2. Records Lean and Lake executable hashes and actual version output.
3. Checks every dependency's actual Git revision, source tree, and clean
   working tree against the unchanged host manifest.
4. Optionally downloads the exact source pins through the existing reviewed
   source fetcher and requests only the direct Mathlib import targets from the
   public cache. This is recorded as cached dependency use, not a rebuild.
5. Compiles every registered native module in dependency order and every
   independent consumer into a private stage with no stale project objects.
6. Runs a separate generated axiom-report consumer and rejects missing,
   duplicate, unexpected, or nonstandard reports. Only `propext`,
   `Classical.choice`, and `Quot.sound` are accepted.
7. Compiles three literal semantic negative consumers: negated Möbius sign,
   repaired total +2 instead of -2, and bit-polynomial coefficient 1 instead of
   2. Each must exit 1 with a type mismatch at its intended theorem application.
   Missing imports, unknown names, timeouts, other errors, and accidental
   successful elaboration invalidate the negative control.
8. Rechecks source/fixture hashes and dependency source trees after compilation.

The evidence directory contains `preparation.json`, `result.json`, dependency
source receipts, and a log with exit code, command, SHA-256, and duration for
each compiler/version/cache/source-fetch process. A failing command is retained
and cannot produce a successful result. Object hashes describe this execution;
they do not constitute a cross-stage reproducibility claim.

## Fresh stage commands

Use the full baseline SHA frozen in the registry for `BASELINE`. Run from the
reviewed checkout. Both the stage and evidence directories must be new and
outside the checkout. The runtime bootstrap is the unchanged host bootstrap
used by the existing authenticated runtime action.

```bash
python3 -B verification/round8-native-20261214/test_foundations.py
python3 -O -B verification/round8-native-20261214/test_foundations.py

python3 -B verification/round8-native-20261214/verify_foundations.py prepare \
  --repo . --registry verification/round8-native-20261214/FOUNDATIONS_REGISTRY.json \
  --baseline BASELINE --stage /tmp/round8-native-stage --out /tmp/round8-native-evidence \
  --require-clean

bash verification/step4-pr333/integration-20261209/bootstrap_runtime.sh host \
  /tmp/round8-runtime /tmp/round8-runtime-evidence

python3 -B verification/round8-native-20261214/verify_foundations.py run \
  --baseline BASELINE --stage /tmp/round8-native-stage --out /tmp/round8-native-evidence \
  --runtime-root /tmp/round8-runtime/lean-4.33.0-rc2-linux \
  --runtime-receipt /tmp/round8-runtime-evidence/authentication/runtime-receipt.json \
  --require-clean --require-runtime-auth --fetch-dependencies --fetch-cache
```

For a development run with existing exact dependency sources and cached
objects, preparation accepts `--dependency-root /ABSOLUTE/PACKAGE/DIRECTORY`.
It links that directory into the new stage and records reuse. Omit
`--fetch-dependencies` when executing that stage. `--source-root` can select an
explicit local source overlay while `--repo` provides the baseline Git context;
do not use `--require-clean` for that local-overlay mode. All source/fixture
hashes still must match the separately authored registry.

## CI scope

`.github/workflows/step4-round8-native-foundations.yml` runs the rejection
tests and separate native source-authority controls, prepares a fresh isolated stage, reuses the reviewed host runtime
action, fetches the exact manifest sources, requests the selective Mathlib
cache, and executes the real compiler and consumers. It uploads retained
evidence even when a step fails. It has read-only repository permission and
does not merge, publish, rewrite an old seal, or alter the original qualifiers.
