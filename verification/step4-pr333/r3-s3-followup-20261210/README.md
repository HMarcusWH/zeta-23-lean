# Executable narrow S3 dependency enforcement

`narrow_s3_policy.py` implements the earlier per-root S3 dependency proposal without changing the existing R2 auditor or any frozen registry. Its immutable `S3_NARROW_POLICY.json` is byte-identical to the original 87-binding proposal. The proposal's historical status fields remain untouched; new execution receipts record whether the implemented gate actually passed.

## Enforcement

1. Authenticate all 87 declaration bindings in 45 modules against the assigned commit, exact paths, Git blobs, SHA-256 digests and sizes. Compare each effective source at the requested checkout head with its live worktree bytes. Authentication covers every binding even if a selected graph uses only the generic kernel root.
2. Admit only the exact independently recorded `SourceMatch` repair in `SOURCE_REVISIONS.json`, from assigned blob `b59f1487277b258bc1f2b930e3423056c3ede86c` to `a3e9a3409a29fd479a515f9165fd48e964227f3f`, at immutable source commit `1f3bfd3f0fda16b60a06c963c0002462a2364fa6`. Arbitrary revision receipts are rejected. The later `ComparisonFormsOfRowPos` repair is outside these 87 bindings; its source-cone/stage binding remains the existing qualification driver's responsibility.
3. Call unchanged `qualify.audit_graph` for the real `STEP4_DEPENDENCY_CLOSURE_V1` format, complete edge channels, theorem-root origins, finite source-module allowance, permitted axioms, closed edges, footer and union reachability.
4. Traverse each requested root separately. Reject its forbidden names, require every declared input to be reachable from that root, and require the exact module origin of every bound declaration encountered. Type, value, structural and instance edges are inspected. Keep the two retained conditional receiver profiles separate from strict independent routes.

The immutable policy covers the original 22 S3 roots plus three existing retrospective R2 roots. The three new actual-map candidates are separate supplemental work and are not silently added to these 25 profiles.

## Interfaces

`authenticate_policy_sources(repo, source_head, policy, revisions_path)` authenticates all 87 source bindings. `audit_narrow_graph(gate, graph, roots, allowed_modules, scope, policy, source_auth, base_policy)` is the reusable narrow graph gate for these 25 roots; it always delegates graph validation to the unchanged R2 auditor. Its direct return is graph-policy evidence, not independent evidence that a caller supplied a real compiler export.

The command-line `enforce` and `verify` phases provide the fully authenticated integration for the existing R2 `s3-actual` and `s3-kernel-rank` scopes. They first call unchanged `qualify.verify_closure`, thereby requiring the existing stock, source, object, exporter and graph receipt chain. The new receipt binds that verified context, the actual graph digest, exact source head/tree, source revision receipt, all 87 bindings and each root's result. `verify` re-executes the full adapter gate and compares the receipt exactly. No graph-only command can manufacture that authenticated receipt.

For original S3 graphs qualified by their older drivers, use the same inner graph gate after that driver's authenticated stock/exporter/graph context. Do not call a direct graph-policy result an authenticated full-stage receipt.

## Commands

Run the controls from this directory:

```bash
python -B -m unittest -v test_narrow_s3_policy
python -B -O -m unittest -v test_narrow_s3_policy
```

Authenticate current source bytes without running Lean:

```bash
python -B narrow_s3_policy.py authenticate \
  --repo /absolute/path/to/checkout --head FULL_COMMIT \
  --source-revisions SOURCE_REVISIONS.json \
  --receipt /absolute/path/to/new-source-auth.json
```

After the existing R2 stock and closure phases have produced their actual receipts:

```bash
python -B narrow_s3_policy.py enforce \
  --repo /absolute/path/to/checkout --head FULL_COMMIT \
  --scope s3-actual --out /absolute/path/to/existing-qualification \
  --stage /absolute/path/to/authenticated-compact-stage \
  --source-revisions SOURCE_REVISIONS.json \
  --receipt /absolute/path/to/new-narrow-enforcement.json

python -B narrow_s3_policy.py verify \
  --repo /absolute/path/to/checkout --head FULL_COMMIT \
  --scope s3-actual --out /absolute/path/to/existing-qualification \
  --stage /absolute/path/to/authenticated-compact-stage \
  --source-revisions SOURCE_REVISIONS.json \
  --receipt /absolute/path/to/new-narrow-enforcement.json
```

The existing driver requires a clean source checkout for actual qualification. Commit reviewed adapter files before attempting the authenticated integration. New receipt creation is exclusive: an existing receipt is never silently overwritten.

## Controls and claim boundary

Tests use the real exporter JSONL shape. Complete valid synthetic graphs exercise the actual two-root scope, generic kernel scope and all 25 profiles. Three targeted controls first demonstrate broad-auditor acceptance, then require narrow rejection for historical row positivity, a required input reachable only from the wrong root, and an intermediate declaration at the wrong allowed module origin. Further controls cover every channel, incomplete edges, unmatched instances, unreachable nodes, graph changes, policy weakening, source-revision tampering, missing source authentication and a changed unused bound source in a private temporary source view.

All test graphs are explicitly synthetic. Passing these tests validates enforcement behavior; it does not qualify a Lean theorem. Even an authenticated narrow dependency-gate receipt leaves fresh/alternate kernels, repeat and independent dependency rebuilding to their existing gates. It carries no standalone proof acceptance or original-unit discharge.

## Executable original direct four-root qualification

`direct4_qualify.py` connects the original S3.09 wrapper, direct enough root, direct exact-family root and direct terminal to an authenticated compact stage. It reuses the unchanged R2 environment/runtime/source-inventory gates, resource profile, command runner, rigid type/universe/binder comparator and five comparator controls. It preserves the exact existing row-positive literal (honestly marked retrospective) and original frozen completion literal.

The stock phase builds only the necessary fixture prerequisites first, compiles both unchanged literal fixtures, then builds the candidate cone. It runs the positive and four intended negative comparator controls before checking all four actual roots and their axiom reports. No selected candidate module may occur in the fixture prerequisite cone. Every recorded compiler argument, command order, packet source, source/head/fixture identity, runtime/package pin, retained object and live project dependency object is rechecked.

The closure phase re-verifies stock, runs the exact dedicated RH endpoint guard extracted from unchanged `s3_direct.py`, exports the four actual roots using unchanged `Step4Closure`, and applies the executable narrow policy per root. `verify` rechecks the complete stock and closure context. A caller-supplied graph alone cannot create a direct-four stock/closure receipt.

Use the existing compact preparation recipe and its source receipt. Stock requires a fresh project-object tree; cached package objects retain their separate provenance. Commit reviewed driver files first so the requested source HEAD is clean. Plan and stock outputs must be separate fresh external directories.

```bash
python -B direct4_qualify.py --help

python -B direct4_qualify.py stock \
  --repo /absolute/path/to/checkout --head FULL_COMMIT \
  --stage /absolute/path/to/authenticated-compact-stage \
  --source-receipt /absolute/path/to/existing-preparation-receipt.json \
  --runtime-receipt /absolute/path/to/runtime-receipt.json \
  --out /absolute/path/to/fresh-direct4-evidence

python -B direct4_qualify.py closure \
  --repo /absolute/path/to/checkout --head FULL_COMMIT \
  --stage /absolute/path/to/authenticated-compact-stage \
  --out /absolute/path/to/fresh-direct4-evidence

python -B direct4_qualify.py verify \
  --repo /absolute/path/to/checkout --head FULL_COMMIT \
  --stage /absolute/path/to/authenticated-compact-stage \
  --out /absolute/path/to/fresh-direct4-evidence
```

`plan` writes the exact packet and source/import plan without invoking Lean. It labels its output `SOURCE_PLAN_ONLY_NOT_EXECUTED`. The targeted Python controls are run with `python -B -m unittest -v test_direct4_qualify` and again with `-O`; they do not constitute execution of the intended Lean rejection controls. Independent repeat, dependency rebuild and the unchanged alternate-checker/preflight chain remain separate gates. The driver neither bypasses nor relabels a failure of those gates.

## Actual projected-map and physical-lift qualification

`actual7_qualify.py` is a separate proposed seven-root scope. It checks the three unchanged actual projected-map candidates and four physical-lift candidates against separately frozen literal fixtures. The original projected-map fixture remains fixed at `e7d644a733554b784d97940821125b3f6a0f6efb`; the physical fixture was independently committed at `f479810e046e0714289dca06d559a50691aa37c3` before its candidate existed. `RankPhysicalRoots.json` preserves their proposed status and exact required-input/exclusion cuts.

Stock requires an already verified same-head direct4 stage. It authenticates all reused project objects, compiles both independent fixtures before either candidate module, then runs the unchanged rigid comparison and controls for all seven roots. It does not rewrite a frozen registry. The physical conclusions retain the caller's positive rational scale and every original twist. The matrix conclusion is for fixed bases of the original ramified source and the actual theta-one range. Nonzero complex rank or a matrix entry does not certify a nonintegral valuation quotient, an affordable selected-family index, or strict independent M48 normalization.

## All 87 actual compiler origins

`origin87_qualify.py run` requires real direct4 stock and closure receipts. It compiles only the two additional bound-origin modules missing from the direct cone and asks the pinned compiler for the exact origin of every one of the 87 bound declarations, including definitions. The exact ordered population, live and retained extra objects, command records, source bytes and donor receipts are verified before and after the census. The two conditional modules receive metadata coverage only. Use `verify` to recheck the complete receipt.

## Fresh and alternate kernels

`kernel_qualify.py` accepts only `s3-original-direct4` and `s3-actual-physical7`. Its `fresh`, `alternate`, `verify-fresh` and `verify-alternate` phases require authentic stock and closure evidence for that exact scope and source. The alternate phase retains the unchanged mandatory sandbox preflight, all original primitive exports, both Nanoda and stock-kernel acceptance, and the real forbidden-axiom negative control. The registered generic M47 scope continues to use unchanged R2 qualification. Cached dependency authentication does not establish an independent source rebuild. Successful individual receipts make no automatic scientific admission or original-unit discharge.
