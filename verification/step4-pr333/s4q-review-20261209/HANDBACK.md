# S4.Q fixed-prefix completion — review handback

**9 December 2026. Status: conditional source contribution; independent Q07/Q08 closure and exact compiler qualification remain OPEN.**

This review contributes actual Lean theorem bodies for a common-period/common-fit handoff and an explicit M55 clearing integer. The new source is **uncompiled**. The execution environment became unavailable before an authenticated clean module replay. This report does not promote RH, C1, Step 4, any original supplier, or any terminal.

## Source and review scope

- Audited PR: [#333](https://github.com/HMarcusWH/zeta-23-lean/pull/333), open, draft and unmerged.
- Audited baseline: `35de178dbbca5700ec884f368ec7849075a296fe`, tree `d5de256b4896caeb40e51479943992fd6701e4c7`.
- Main/base: `f6471f0e2027e2aaaca1315e0768826ee01e5840`.
- Sealed arithmetic parent: `21d8cd42b40cfd8dfb4e290b28860cb4615c7ca8`.
- Review branch: `research/s4q-common-prefix-review-20261209`. Only this new branch is changed by this handback.
- New data/expected-source freeze: [`853493979792613cf2985664b76de3a96502e52c`](https://github.com/HMarcusWH/zeta-23-lean/commit/853493979792613cf2985664b76de3a96502e52c). The three new expected propositions were independently authored from the intended receipt semantics and committed before the new constructor proof bodies. This is a source freeze, not an elaborated type digest.
- The original `CONTRACTS.json` blob `35e3a76164f898cb8fac8183827d52e953d46e92`, original fixtures, compiler pins, source seals and global claim flags are unchanged.
- Complete machine-readable disposition and source hashes: [evidence.json](evidence.json).

No original Q07/Q08 target is weakened or replaced in this branch. The existing `PeriodTraceWitness` repair was already present and is not repeated.

## 1. Concrete implementation

| Source | Contribution |
|---|---|
| [CommonPrefixQuotientData.lean](../../../Zeta23Arithmetic/Research/Step4Compression/S4Q/CommonPrefixQuotientData.lean) | Keeps an actual M49 completion indexed by an externally fixed period and fitted family. |
| [CommonPrefixQuotientReceipt.lean](../../../Zeta23Arithmetic/Research/Step4Compression/S4Q/CommonPrefixQuotientReceipt.lean) | Constructs the receipt from relative span; selects one fit before every prefix; exposes the actual full completion, both local recombinations, uniform covolume, Schur price and literal-fit S34 height receipt. |
| [TraceCommonPrefixQuotientReceipt.lean](../../../Zeta23Arithmetic/Research/Step4Compression/S4Q/TraceCommonPrefixQuotientReceipt.lean) | Reuses the existing trace period to select one period and one fit before all prefixes. |
| [M55ExplicitClearing.lean](../../../Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ExplicitClearing.lean) | Gives a datum-only positive clearing integer and a divisibility proof for every actual end-chain step. |
| [M55ActualInvariants.lean](../../../Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ActualInvariants.lean) | Uses that explicit integer in the existing local invariant. Its public statement and total allowance are preserved. |
| [CommonPrefixQuotientExpected.lean](../expected/CommonPrefixQuotientExpected.lean) | Separately authored expected source for the three new constructors; imports data and the existing relative-period module, not the new proof modules. |

### Common witnesses before every prefix

The new mathematical order is:

```text
for each actual datum D:
  choose c and theta
  for every n, literal y, V, delta and its existing prefix certificates:
    choose one actual completion w
    retain that same w at every complex automorphism and local embedding
```

The construction first calls `fixedCompletion_of_relative_span` on the supplied `y`. It then changes only `theta` and its `fit` proof in the returned M49 record. This is justified because the generator-integrality and prefix-index fields already quantify over every eligible twist. The actual rows, generators, period, index sequence, independence, dimension equation and all-embedding covolume remain definitionally unchanged.

Thus the entire function `gamma(iota) = c(theta(iota)) / c(1)` is common before the prefixes. The index sequence may depend on the prefix, but within its receipt the same sequence is charged in both local recombinations. The matrices may depend on the local embedding; the completed rows do not.

The exact S34 `HeightReceipt` is constructed with the original common `theta`, rather than choosing a new fitting family after obtaining a determinant estimate.

The exported theorem names use the namespace `Zeta23Arithmetic.Research.Step4Compression.S4Q`:

- `fixed_prefix_receipt_of_relative_span`
- `common_prefix_receipts_of_relative_spans`
- `trace_common_prefix_quotient_receipts`
- `CommonPrefixQuotientReceipt.gamma_eq`
- `CommonPrefixQuotientReceipt.quotient`
- `CommonPrefixQuotientReceipt.full_covolume`
- `CommonPrefixQuotientReceipt.schur_price`
- `CommonPrefixQuotientReceipt.recombine_pair`
- `CommonPrefixQuotientReceipt.forward_height`
- `CommonPrefixQuotientReceipt.height_receipt`
- `CommonPrefixQuotientReceipt.price`
- `CommonPrefixQuotientReceipt.complement_eq_zero`
- `CommonPrefixQuotientReceipt.complement_eq_rowDim`

These are source bodies, not newly accepted theorem receipts.

### Empty and singular cases

The constructors allow `n = 0`; no positive-prefix assumption is added. A full prefix has `k = 0` by the unchanged dimension equation. The full-covolume projection uses the existing Fischer estimate and does not invert a singular prefix Gram. The Schur projection retains its actual nonzero-determinant hypothesis. The original Q02 singular-prefix and Q03 empty-block branches remain unchanged.

### Explicit M55 integer

For a fixed actual datum, set

```text
A = gProd ^ b1
R = 2 * n(m)
B = b1 * r^4
nu_step = A^(2*f*R^2) * (A*d)^B.
```

The existing actual rank and box bounds imply, for every allowed end-chain step,

```text
A^(2*f*card(EndIndex(z,j+1) × EndIndex(z,j)))
  * (A*d)^boxes(endWeightData(z), card(EndIndex(z,j+1)))
    divides nu_step.
```

The new helper proves this by the actual two rank bounds, the actual box bound, and natural-power divisibility. It uses no division by a local nonunit. Its declarations are `Data.m55StepClearer`, `Data.m55_step_clearer_ne_zero`, and `Data.m55_step_clearer_dvd`.

The total integer still has the original form

```text
Nint = (product_tau (A*N1)^(m*abs(L_tau))) * (nu_step^m)^2.
```

Both chains and the branching-character factor remain paid. The old inline divisibility tactic bounded the same two ranks and box count and then used divisibility by the same maximum expression. Consequently the adaptation exposes the original witness without raising its price. Unfolding it leaves the existing `Nint <= exp(x^99*b^2)` logarithmic proof path.

This is not evidence that the old named metavariable failed to infer. No such compiler failure was observed. The change makes the common integer reviewable.

## 2. Existing Q07/Q08/Q09 are hybrid source candidates

The actual current Q08 body is:

```lean
shared_targets_via_m48_hybrid.2.2.2.1
```

Q07 projects its full-completion fields. Q09 applies the existing quotient scalar/height receiver. These bodies already existed on the audited baseline.

The source-level budget derivation retains the same prefix and values. With `d = n+k`, `L = logB*budget`, and `H = mainHeight`, it obtains

```text
(2*d+n)*L + 2*delta + k*(b^3/4-H) <= (23/2)*n*L
Q + k*g <= k*b^3/4
(23/2)*n*L <= 12*n*L <= n*logB^2*budget.
```

The last comparison uses the actual `64 <= logB` bound. Positive `n` comes from the strong-prefix record and row positivity. This candidate derivation does not assume star. Its quantification over every actual `P,D` supplies the intended rebase scope if the terms qualify.

See the baseline [SharedCompletionSuppliers](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/Continuation/SharedCompletionSuppliers.lean), [M49TaggedCore](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/Continuation/M49TaggedCore.lean), and [M25AggregateComposition](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/Continuation/M25AggregateComposition.lean).

### First remaining strict supplier

The precise independent input is a qualified proof of the existing proposition

```lean
∀ (P : Parameters) (D : Data P), Nonempty (M48Normalization D)
```

with the permitted independent dependency mechanism. The existing hybrid candidate is a source inhabitant of this type; it is not the independent proof requested.

The [exact current structure](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean) requires one positive rational `q` and one integral generating set `S`, chosen before all translates, selected rows, automorphisms, primes and twists. They must simultaneously give:

1. Actual spanning of the ramified columns.
2. The original uniform norm bound `exp(mainHeight - m*remainder + logB*budget)`.
3. The actual `IndexLe` bound `card(t)*finrank(Column)*budget` for every family drawn from that same scaled source.

The current hybrid served/level-prime index branch retains `exists_indexDvd_Bmu_divisible`. Reducing the unmarked-prime exponent does not remove that dependency. The new common receipt does not supply this missing independent normalization.

## 3. Eleven-unit disposition

No new-head stock, exact-type, axiom, four-channel closure, independent-repeat or alternate acceptance for these units is established by the evidence inspected in this review.

| Unit | Actual source state | Disposition in this handback |
|---|---|---|
| S4.Q01 | Projector, residual Gram, PSD and Schur body in `QuotientCovolume.lean` | Existing support candidate; no promotion |
| S4.Q02 | Singular-prefix determinant-zero body | Existing support candidate; no promotion |
| S4.Q03 | Spectral AM-GM and separate empty block | Existing support candidate; no promotion |
| S4.Q04 | Actual all-embedding receiver in `ActualCovolume.lean` | Conditional candidate; no promotion |
| S4.Q05 | Original determinant/height receiver in `ActualHeight.lean` | Conditional candidate; no promotion |
| S4.Q06 | Scalar proof in `QuotientCompletion.lean`, without division | Existing support candidate; no promotion |
| S4.Q07 | Projects the hybrid Q08 receipt | Independent supplier OPEN |
| S4.Q08 | Hybrid common completion plus original budget | Independent supplier OPEN |
| S4.Q09 | Original receiver from hybrid Q08 | Independent replacement unqualified |
| I333.S4Q.C | `QuotientSupplier -> RiemannHypothesis` | Conditional candidate |
| I333.S4Q.T | Quotient star plus M51 selector and parameter/weighted upper transfer | Terminal unqualified; no scientific admission |

The terminal depends on the signed-selector and upper-transfer chain in addition to the completion. Its source is not merely a direct call to C.

## 4. Qualification evidence and limits

### What was actually verified

- The PR head and tree match the assignment baseline. A fresh API read at 14:49:45 UTC still reported draft/open and the same head.
- The independently downloaded [source-composition artifact](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/artifacts/16295860370) reproduces the reported source receipt: 8,017 paths; 17 normal and 17 optimized policy tests. Its status is `PASS_SOURCE_SCOPE_ONLY`, with `proof_acceptance=false`, `current_compiler_accepted=false`, and `canonical_admission=false`.
- ZIP SHA-256: `c0cc774c6e9521e79284e10a71571c7800d29a63270b2e9f4f282baca1a9ffb4`.
- Source receipt SHA-256: `aaa62af2caafff4176b821265d02e252215ad55d2b99d80c33391deb7397dd7a`.
- Local baseline `python3 -B verification/step4-pr333/test_assembly.py`: **6 tests PASS**, exit 0. This verifies source/diagnostic controls, not Lean proofs.
- The optimized local suite was started, but its final output was not recovered after the execution service disconnected; it is not counted as a pass.
- The available Lean executable reported **4.35.0**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The required compact Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- A static scan of the new source and adapted M55 file found no `sorry`, `admit` or axiom declaration tokens outside comments. This is not an axiom-closure audit.
- The three original period/relative fixtures were compared to their own frozen Git blobs and remained identical.

No new Lean elaboration, expected-type comparison, axiom report, full proof graph, independent repeat, alternate-kernel run or candidate finite-control run was completed. The host 4.33.0-rc2 epoch was not replayed.

### Current jobs at the inspected snapshot

The snapshot was observed before 14:43:37 UTC; these are not promises about later outcomes.

- [Shared period run 48322795205](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795205): period job `148369606903`, attributed-completion `148369607159` and attributed-population `148369607183` were queued.
- [Paper run 48322794842](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322794842): completion `148369605919`, covolume `148369605886` and long `148369605991` were queued.
- [Contract replay 48322795036](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795036): source job `148369646044` was queued.
- [Direct S3 48322795270](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795270): job `148369606562` was in progress at exact-declaration compilation.

### Existing repairs and compiler debt

The current `PeriodTraceWitness.lean` blob `fc9435a86abbfc367340ec4fc9452620c378bace` already contains qualified `Submodule.map_span` and `simp ... <;> rfl`. Historical [job 147990779356](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48212138590/job/147990779356) explains those repairs; it is not a failure of the repaired current file.

The hybrid path still has a separate historical `Twist` versus `MFoldTwist` failure in [job 147932143245](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48194939065/job/147932143245). Its affected `M48UnmarkedScale.lean` blob is still `abd20189002c3b559241f2182ebe95c88bd6781a`. That is historical compiler evidence plus unchanged source identity, not a new-head replay. The M48 owner must coordinate its correction; this branch does not alter it.

The packet's per-lane workflow and `expected/s4q/ExpectedTypes.lean` URLs are stale. The active interfaces are `step4-pr333-shared.yml`, `step4-pr333-paper.yml`, `step4-pr333-orchestrate.yml`, `PeriodTraceWitnessExpected.lean`, `RelativePeriodCompletionExpected.lean`, `QuotientSourceExpected.lean`, and `QuotientHeightExpected.lean`.

## 5. Retained costs, provenance and failed shortcuts

Alpöge / Claude / Anthropic attribution and upstream `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` are retained.

The trace instantiation still depends on the actual tidy-grid surjection, `gridPeriod_climb`, `gridPeriod_eq_endPeriod`, short-grid spanning, dual coefficient tests and M55's class-invariant trace. The explicit clearing helper retains primitive vacuum integrality, jet divisibility, rank/box and branching bounds. The height projections retain M49's actual determinant and reciprocal-height machinery.

The narrower period replay deliberately excludes old endpoint roots while requiring `gridPeriod_climb`. It does not certify independence from the whole geometric foundation. A smaller price exponent does not change this.

The current M55 universal set-membership interface has the actual labelled class count and distinguishes pointwise set addition from multiplication of a single element. The patch changes neither count nor equivariance. A stronger per-term compatible class-path certificate would be further provenance work; it is not invented here as a new frozen S4.Q prerequisite.

The following shortcuts were excluded by the source review:

- Replacing the short prefix after seeing a long comparison.
- Choosing separate bases at different complex automorphisms.
- Choosing new period denominators after seeing each row or local test.
- Concluding integrality of a quantity merely because an integer multiple is integral at a prime dividing that integer.
- Dropping the ordinary class-sum multiplicity or one of the two chain-clearing factors.
- Treating separate norm-dependent decompositions as one universal trace.
- Treating source composition, expected-source files, finite controls, or absent direct endpoint names as proof qualification.

Removing the direct `JointCompletion` import from the new proof file does not erase its inherited import presence through existing M49 data. No terminal proof value is explicitly called by the new constructors; the requested four-channel audit must still verify the actual dependency claim.

## 6. Integration handoff

The actual typed handoff is `CommonPrefixQuotientReceipt`. S4/S34 consumers can keep the receipt until they need its exact `FullQuotientCompletion` or literal-fit `HeightReceipt` projection. This preserves the selected short scale, rows, index sequence and common gamma.

Before integration:

1. Reconstruct the authenticated compact stage using the original pinned source/manifest and approved overlays. Do not substitute current files for missing historical blobs.
2. Elaborate the new data and independently frozen expected source before the three constructor bodies. Compare the exact types and inspect axioms.
3. Build the unchanged relative-period cone, the new M55 helper/adaptation, and the common-prefix/trace modules; repair only compiler-confirmed defects.
4. Replay the six shared period roots and three relative declarations separately, then the Q07/Q08/Q09 and original upper/terminal receivers. The relative stock checker alone does not provide closure or alternate acceptance.
5. Export the type/value/structural/instance graph with the intended forbidden-origin cut, run the independent repeat and alternate kernel, and record exact source/object/export hashes.
6. Coordinate the M48 multifold interface repair and retain the independent-normalization obligation unless an admissible supplier is actually proved. Adopt the authored source delta through the existing composition process; do not transplant or relax a historical seal.

The original target registry and global holds are untouched. This branch is a reviewable mathematical source contribution with an explicit unresolved supplier, not an independently established S4.Q completion.
