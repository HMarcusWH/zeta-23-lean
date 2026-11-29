# Compact window proof qualification

This workflow reuses the compact arithmetic and fixed-strip/Perron source of
the proof checked at `75c200a9c90f96c5b67e468afd1d8a3afeda4188`. It adds an
eventual-bound-to-window adapter and checks two complete compositions:

| Closed declaration | Consumer |
| --- | --- |
| `Zeta23.RHReference.riemannHypothesis_compact_windows` | Native energy, C1, and the actual generated even/odd pair |
| `Zeta23.RHReference.riemannHypothesis_compact_displacement` | Native energy and the quantitative displacement contradiction |

Both declarations must have the literal stock type `RiemannHypothesis`, with
no premises. The shared supplier uses attributed compact arithmetic, fixed-strip
zero exclusion, and Perron transfer. It does not reuse a previously closed RH
theorem. It is distinct from the original development's pre-zero-exclusion
window supplier, which remains a separately scoped candidate.

## Source identity

`SOURCE_POLICY.json` seals exactly eight added mathematical files. Four
conditional consumer/interface modules retain their exact bytes from
`c77d4f30451052bb2b6720275649be43e0762f71`; four new modules supply the compact
adapter and its two terminals. The immutable historical strict validator first
reconstructs its own pinned source. The additive stage then adds these eight
files and verification-only controls without replacing historical mathematics.

The compiler is Lean 4.35.0, with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The default repository compiler and
all historical source policies remain unchanged. No original arithmetic tree
is acquired. Source receipts record every effective source hash and the exact
candidate head/tree, historical source receipts, verifier hashes, and pins.

## Required formal phases

1. **Source:** reconstruct the pinned source and run source/receipt controls in
   normal and optimized Python.
2. **Common:** compile both complete compositions; check the expected types;
   audit five complete declaration closures; run real Lean rejection controls;
   run the stock Lean checker on each terminal module.
3. **Independent:** independently reconstruct and build the same source, repeat
   the audits, and run `leanchecker --fresh` on each terminal module.
4. **Alternate windows and alternate displacement:** in two separate fresh hosted
   jobs, qualify a real nonroot bubblewrap/user-namespace runtime, accept a clean
   fixture and reject an extra-axiom fixture, then run the route's Mathlib-only
   exact-RH comparator with Nanoda and the Lean default kernel. Both jobs are
   mandatory; their separate receipts bind the exact comparator invocation.
5. **Aggregate:** reject missing, failed, skipped, stale or tampered evidence;
   require equal source and complete audit hashes across the common and
   independent builds; bind all phases to one head/tree/run/attempt.

These phases run on ordinary hosted GitHub runners. Python 3.12 is explicit in
every job; the alternate checker retains the successful historical Ubuntu 22.04
sandbox runtime. The other jobs use Ubuntu 24.04. Only the pinned Mathlib cache
is reused; project compiler objects are absent at the start of each build.
The two alternate jobs have independent six-hour budgets. The previously
accepted single-terminal alternate job took approximately 290 minutes, including
approximately 69 minutes of export and kernel verification after source
compilation. Combining two such comparisons sequentially would leave almost no
margin even if the second compilation reused every shared object.

The complete dependency audits traverse declaration types, proof values, opaque
values, inductive constructors and recursor rules. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted. The audits reject original
supplier dependencies, old closed RH endpoints and definitional aliases of such
endpoints. The displacement audit additionally excludes the explicit C1 and
generated-pair route declarations. Source imports alone are not proof edges.

The verification-only `SmokeFixtures.lean` deliberately contains an axiom and a
placeholder, and the two trusted challenge files contain statement placeholders.
None is imported by either production terminal. Their purpose is to demonstrate
rejection and bind the independent expected statements, respectively.

## Reproduction and status

Use a clean committed checkout on Linux. The workflow is
[`compact-window-review.yml`](../../.github/workflows/compact-window-review.yml).
Its entry point is:

```bash
export SOURCE_SHA="$(git rev-parse HEAD)"
bash verification/compact-window/run.sh "$PWD/compact_epoch" "$RUNNER_TEMP/result" prepare
bash verification/compact-window/run.sh "$PWD/compact_epoch" "$RUNNER_TEMP/result" source
```

For the compiler/checker phases, follow the pinned setup and source-lock steps
in the workflow. They need separate fresh stages and result directories. Do not
combine evidence from different attempts. `stage.py --seal` is an explicit
review operation for the fixed eight-file inventory; it cannot add arbitrary
source paths.

A `COMPACT_WINDOW_REVIEW_PACKET_V1` receipt reports **formal proof qualification**
only after every formal phase passes. It does not assert repository canonical
freshness, independent human review, or project admission. Those remain separate
checks, including the canonical freshness job in the documentation workflow.
The previously checked strict proof and its original receipt retain their exact
historical scope throughout.
