# Actual physical transport: candidate and executable supplemental gate

## Source state

The literal fixture was written before the candidate and frozen by the parent
in commit `f479810e046e0714289dca06d559a50691aa37c3`, whose parent is
`95ce9fd77b902fa0ad53393f87acb36ee4a7547c`. The fixture blob is
`535fb5af0d19559bd55e860c861bf4c1c8c21724`; its SHA-256 is
`a308f83b47e1f6df4ceb8a836a3284a88cf4f735c7f36c4071344d356cdba210`.
Only after that confirmation was `M47ActualPhysicalMapRank.lean` written.

The candidate was reviewed independently by the parent and `strong_blocks`.
Neither review found a concrete type, API, scalar, or definitional-transport
mismatch. No Lean process was run by this agent. The candidate remains work
in progress pending actual compact-epoch execution and the subsequent gates.

All artifacts here are outside the shared checkout. The intended source path
is `Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualPhysicalMapRank.lean`.
The driver, supplemental mapping and Python controls are intended for
`verification/step4-pr333/r3-s3-followup-20261210/`. The parent already froze
the physical fixture in that directory's `expected/` subdirectory.

## Exact mathematical transport

For the caller's same rational `q` with `0 < q`, let
`f = (q : ℂ) • D.projectedPoincare s`. Original all-twist injection is
`(D.iotaAtLevel_injective ϑ).comp D.rows.subtype_injective`.

The image of `D.Θ ϑ ∘ₗ f` is the image of the restriction of `D.Θ ϑ` to
`f.range`. This restriction is injective. The pinned APIs
`LinearMap.range_comp`, `range_domRestrict`, `finrank_range_of_inj` and
`range_smul` therefore give the exact equality of its rank with the rank of
the original unscaled projected map. One private actual-map lemma records
this equality; it is not a public generic inequality.

The first two public roots transport the existing actual-map lower bound and
positive-rank theorem. The third uses the existing actual-map nonzero theorem
directly: a zero physical composite would, by injection, make `f` zero, and
the nonzero scalar would then make the original projected map zero.

The fourth root keeps supplied bases of the original ramified source and the
literal theta-one range carrier. Its matrix is exactly
`LinearMap.toMatrix p b (D.m47LiftMap ∘ₗ f)`. Since
`D.m47LiftMap = (D.Θ 1).rangeRestrict`, applying the range subtype recovers
the original physical composite definitionally. Thus this range-restricted
map is nonzero. `LinearMap.toMatrix p b` is a linear equivalence, so the
matrix is nonzero and has a nonzero complex entry.

The coefficient is unchanged:

`(1 - (5001 / 1000 : ℝ) * (D.b ^ 4)⁻¹) * (finrank ℂ D.Column : ℝ)`.

No scale is selected or altered. No metric identity, normalized row family,
valuation-quotient pivot, integral-index estimate or affordability claim is
introduced. A nonzero complex entry does not imply a nonintegral quotient
pivot; that arithmetic obligation remains separate.

## Exact seven-root scope

`RankPhysicalRoots.json` fixes three existing actual-map roots and four new
physical roots, the two literal fixture commits and hashes, candidate source
hashes, expected propositions, required proof suppliers and their origins.

| Root | Literal expectation |
| --- | --- |
| `Data.m47_actual_projected_rank_lower_candidate` | `R3S3Expected.ActualMapRank.RankLower` |
| `Data.m47_actual_projected_rank_pos_candidate` | `R3S3Expected.ActualMapRank.PositiveRank` |
| `Data.m47_actual_projected_ne_zero_candidate` | `R3S3Expected.ActualMapRank.NonzeroMap` |
| `Data.m47_actual_physical_rank_lower_candidate` | `R3S3Expected.PhysicalMapRank.RankLower` |
| `Data.m47_actual_physical_rank_pos_candidate` | `R3S3Expected.PhysicalMapRank.PositiveRank` |
| `Data.m47_actual_physical_ne_zero_candidate` | `R3S3Expected.PhysicalMapRank.NonzeroMap` |
| `Data.m47_actual_physical_coordinate_nonzero_candidate` | `R3S3Expected.PhysicalMapRank.ThetaOneCoordinateEntry` |

The new policy applies 40 strict exclusions to this rank scope, including the
old spread/row-positive/assembly paths, F3 row-mass receivers, `Data.short_forms`
and the M48 normalization receiver. It does not alter the original narrow
policy or that policy's retained allowance for original family/terminal roots.
All four exported reference channels are traversed. Required suppliers are
checked independently for each root, with exact bound intermediate origins.
Definition names that may unfold are origin-checked when reached; literal
fixture comparison and authenticated source bytes retain their exact maps.

## Executable qualification without a duplicate dependency build

The reviewed direct4 cone contains 1,187 project modules. The existing actual
rank plus physical prerequisite cone has 802 modules; only `M47ActualMapRank`
is absent from direct4. Adding the physical candidate therefore needs only
two fresh project modules. The driver recomputes this relation from actual
source imports and rejects any prerequisite that direct4 did not authenticate.

`actual7_qualify.py` first calls the real direct4 closure verifier, which in
turn verifies stock, exact types/binders/universes/axioms, all retained/live
project objects, source/runtime/package identity, original closure, narrow
policy and the original endpoint cut. The prerequisite must use the same
final head and the same stage. The new driver requires its own committed
same-head source and the exact fixed candidate hashes.

Both literal fixtures compile before either new candidate. Candidate objects
must be absent before stock starts. The actual-map candidate compiles before
the physical candidate. Existing positive and negative comparator controls
then run, followed by the real seven-root type/binder/universe/axiom consumer.
Only the two new candidate object families are retained in the new evidence;
the existing direct4 verifier authenticates reused dependencies again.

The closure phase compiles the unchanged four-channel exporter, executes it
on the seven actual theorem roots, applies the original auditor and the new
strict per-root policy, and reverifies stock. Verification binds exact source,
argv, cwd, exit status, logs, exporter object, generated driver, graph and
receipt hashes. A caller-supplied graph receipt does not substitute for these
CLI prerequisites.

The public integration API is:

- `SCOPE = 's3-actual-physical7'`
- `CONSUMER = 'R3RankPhysicalProbe.Check'`
- `verify_stock(repo, head, stage, out) -> (q, stock, context)`
- `verify_closure(repo, head, stage, out) -> authenticated closure record`
- `STOCK_FILE = 'actual7-stock.json'`
- `CLOSURE_FILE = 'actual7-closure.json'`
- `GRAPH_FILE = 'actual7-closure.jsonl'`

The stock prerequisite flag is `--direct-out`; closure and verification
recover its bound path from stock. Sources/runtime receipts are retained
under the same names used by direct4, and compiled packet objects are under
`out/objects`. This interface matches the separately drafted kernel adapter.

Execution order after committing the candidate and tooling at the final head:

1. Prepare/update the direct stage using the unchanged source gate.
2. Execute and verify original direct4 stock and closure at that same head.
3. Execute actual7 `stock --direct-out <direct4-evidence>` with fresh output.
4. Execute actual7 `closure`, then `verify` on that output.
5. Apply the separate fresh/alternate kernel and repeat gates; cached package
   reuse is not an independent dependency rebuild.

The stock and closure receipts explicitly leave proof acceptance, full
qualification, independent supplier admission and original-unit discharge
unclaimed.

## Bounded Python verification

Fourteen controls passed under normal Python and `-O`; CLI help also passed.
They cover actual prerequisite-verifier invocation, fixture ordering,
unverified/prebuilt module refusal, immutable policy, per-root requirements,
intermediate origins, old short-forms exclusion, four-channel traversal,
unaccounted instances, historical candidate absence and Git-error propagation.
They execute no Lean or checker command. The source and result hashes are in
`PythonControls.json` and `SHA256SUMS`.
