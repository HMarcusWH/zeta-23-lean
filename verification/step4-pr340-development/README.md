# PR340 native development compilation

This separate workflow produces **DEVELOPMENT_COMPILATION_ONLY** evidence for
the original PR340 research source. It does not qualify the combined PR333/PR340
tree, modify either PR, promote a supplier, or admit RH, C1, or Step 4.

## Exact inputs

- Research commit: `22f55b2e145b5b2c665d023a842163ef700ed67e`.
- Research tree: `ca887788558d32af451a8340f8c53c139eb5de67`.
- Compiler: `leanprover/lean4:v4.33.0-rc2`.
- Mathlib: `51e6992efd06126df61a496bebf8f49482a4e129`.
- Reviewed catalog SHA-256:
  `2599ce8564a3713efc16a50b7337cb64e1610bbb0332eaebfb3c81678da8440f`.
- Original modules: LocalScale (13 theorems), ReciprocalBlocks (19), and
  ScalarDual (17). All 49 roots use the reviewed literal expected statements.

`compile.py prepare` reads the three modules, `lean-toolchain`, `lakefile.toml`,
and `lake-manifest.json` directly from the original Git commit. It verifies the
commit's tree, the source/configuration Git blobs, and the module SHA-256 values.
It copies the three reviewed fixtures after checking their frozen blob and
SHA-256 values. The catalog and fixture bytes are identical to the separate
full-qualification proposals; this runner never generates expected statements.

## Execution and evidence

The workflow triggers only on a push to
`ops/pr340-native-development-20261214`. Install these files on that separate
branch with a predecessor containing the existing Step 4 runtime action and
native verifier helpers. It requests only `contents: read`; credentials are not
persisted, and no secret or write permission is needed.

The existing host-runtime action verifies the pinned official compiler archive
and its installed members. The original manifest's nine dependency source
checkouts are fetched at their exact commits without `lake update`. Mathlib's
pinned cache tool fetches the closure of the 13 direct Mathlib imports used by
the three original modules. This intentionally permits cached dependency proof
objects; it is not an independent dependency rebuild.

The project stage and project object directory must be new. No project objects
are restored from cache. Each original module and literal fixture is compiled
fresh, followed by its actual-versus-expected consumers, rigid universe/binder
checks, and `#print axioms` reports. The unchanged native positive comparator
control and four negative controls run first. After ScalarDual is compiled, an
additional literal challenge omits the two Hilbert instances from full_residual
and must fail at the unchanged exact-type comparator. A failed module is retained
as a failure while the other two modules are still attempted.

The uploaded artifact retains source bindings, exact commands and exit codes,
compiler and dependency identities, raw compiler logs, the generated consumer
sources, runtime authentication, and object digests. A successful receipt has
`status: PASS` **and** `evidence_kind: DEVELOPMENT_COMPILATION_ONLY`.
`full_qualification`, `proof_acceptance`, `canonical_admission`, and
`independent_approval` stay false, with zero supplier promotions.

The combined source policy, complete dependency-closure export, independent
dependency rebuilds, independent repeats, and alternate checker are not run.
They remain obligations of the separate full-qualification campaign. These
development receipts use their own schema and cannot substitute for its gates.

## Commands

The workflow supplies fresh paths under `RUNNER_TEMP` and the authenticated
runtime on `PATH`:

```bash
python3 -B verification/step4-pr340-development/compile.py prepare \
  --repo . --stage "$RUNNER_TEMP/pr340-stage" --out "$RUNNER_TEMP/pr340-development"
python3 -B verification/step4-pr340-development/compile.py compile \
  --repo . --stage "$RUNNER_TEMP/pr340-stage" --out "$RUNNER_TEMP/pr340-development" \
  --runtime-receipt "$RUNNER_TEMP/pr340-runtime-evidence/authentication/runtime-receipt.json"
```

## Reviewed fixture correction — 14 December 2026

[Run 49189465926](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/49189465926/job/151320935876)
compiled all three original modules and all three earlier fixtures, but the
exact-type consumer rejected `ScalarDual.full_residual`. Its literal expectation
had omitted `[InnerProductSpace ℂ E] [CompleteSpace E]`, which the original Lean
declaration retains. The remaining 48 roots emitted individual success markers;
the development aggregate failed and is not a 49-root acceptance receipt.

This revision restores both instances in the literal expected proposition and
repins the catalog. It preserves all original source blobs, compiler pins, 49
roots, and comparator implementations. The former expectation is now an explicit
negative challenge against the actual original declaration. This source revision
still requires a fresh hosted run; prior partial results do not qualify it.
