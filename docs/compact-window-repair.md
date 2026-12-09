# Compact-source repair for the native window endings

At `e8626e4f`, the [29 November compact fallback run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257894687) passed all six jobs, including an independent build and a separate Nanoda comparison for each ending. The [route inventory](../verification/native-three-proof/ROUTES.json) lists these compact fallbacks separately from the two native endpoints in the [4 December referee edition](../papers/2026-12-04/master/README.md). The account below describes the repair at its original November checkpoint.

## Decision and implementation plan

The working path for the two new native endings uses the compact arithmetic
already present in the checked literal-ramp proof. The repair preserves the
checked theorem, reuses the four conditional window/energy/closure modules,
adds a small proved bridge to their common interface, and qualifies both new
compositions on ordinary GitHub-hosted runners.

The repair is based on main `d649f57310bb05a306d3d488ba019e4ab45b0b20` plus
the existing CI/source-classification repair
`3aefdaa46a4a16c5fd9978b9cf65b251c38ca2c1` from [#324](https://github.com/HMarcusWH/zeta-23-lean/pull/324).
It imports neither the original arithmetic supplier nor its verification
workflow. The historical original-source candidates in
[#325](https://github.com/HMarcusWH/zeta-23-lean/pull/325) and
[#326](https://github.com/HMarcusWH/zeta-23-lean/pull/326) remain separately
identifiable at their pinned commits. Their receipts cannot qualify this repair,
and this repair cannot qualify their original-source compositions.

The implementation has five parts:

1. **Preserve the checked baseline.** Keep
   `riemannHypothesis_compact_literal_ramp_candidate` and the historical strict
   source, compiler, comparator, and acceptance records unchanged.
2. **Reuse the compact arithmetic.** Establish a coefficient-one eventual bound
   for the literal source from its proved fixed-strip estimate and the existing
   Perron transfer, without calling an earlier RH theorem.
3. **Reuse the two native endings.** Supply the same complete-window contract to
   the C1/generated-pair closure and to the quantitative displacement closure.
4. **Check the entire new compositions.** Use clean common and independent
   hosted builds, full dependency and axiom audits, exact stock target consumers,
   fresh Lean replay, and separate Nanoda comparators for both terminal roots.
5. **Keep evidence and paper claims aligned.** Bind every receipt to one source
   head/tree and workflow attempt. Regenerate the repository's canonical products
   through their existing producers. State the actual arithmetic source and
   the use of zero exclusion/Perron in any paper describing these compositions.

## Which shorter proof is being reused?

The shorter editions both belong to
[`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
The upstream [README](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md)
reports approximately 76,000 code lines for `grh-compact/` and 300,000 for
`grh/`. Their approximate physical-line totals are 113,000 and 477,000,
respectively. These are upstream edition sizes, not measurements of the
transitive proof closure in this repository. Module counts, source lines,
compiled declarations, and Lake task counts are different quantities.

The compact edition is already attributed and vendored in `Zeta23Arithmetic`.
Both editions use Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The readable edition is useful
for exposition and comparison, but it supplies a quadratic-character-weighted,
residue-class-restricted prime discrepancy, as does the compact edition. It is
not a direct replacement for the untwisted literal-window supplier.
See the readable
[`OneSidedBound.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean)
and [`PrimeSums.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean).

The arithmetic is credited to Levent Alpöge with Claude and Anthropic; the
shorter editions are attributed rewrites of that work. Changing the native
ending does not make the arithmetic independent.

## What passed before this repair?

The strict historical candidate was checked at
[`75c200a9c90f96c5b67e468afd1d8a3afeda4188`](https://github.com/HMarcusWH/zeta-23-lean/tree/75c200a9c90f96c5b67e468afd1d8a3afeda4188),
tree `407055394277264c2a804ba42c2413fc375cea87`, in
[run 45992350728, attempt 1](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/45992350728).
The exact stock terminal was
`Zeta23.RHReference.riemannHypothesis_compact_literal_ramp_candidate : RiemannHypothesis`.
Its complete dependency audit reported only `propext`, `Classical.choice`,
and `Quot.sound`; the common, fresh independent, and alternate-kernel gates
passed. That is formal evidence for that exact object. The review packet's
separate semantic review and canonical admission requirements retain their
stated scope.

The new conditional native modules have narrower historical evidence from the
original-source branches. The complete original arithmetic supplier was not
qualified by those native-only passes. The new compact terminal compositions
likewise require their own exact-source receipts.

## The mathematical bridge

Keep the literal source and native energy unchanged:

\[
G(x)=\sum_{1\le n\le\lfloor x\rfloor}\Lambda(n)(x/n-1)
      -x\log x+(1+\gamma_E)x,
\qquad
E(Y)=\int_Y^{Y^{3/2}}\frac{\max(G(x),0)^2}{x^2}\,dx.
\]

For each requested tolerance \(t>0\), the new supplier chooses

\[
u=\min(t/2,1/4),\qquad 0<u<1/2,\quad u<t.
\]

The existing compact theorem `principal_fixed_strip` excludes zeros to the
right of \(1/2+u/2\), apart from the explicitly excluded pole. The already
implemented `literalRamp_fixed_gap_transfer` yields one fixed amplitude \(A\)
and an eventual estimate

\[
G(x)\le A x^{1/2+u}.
\]

Because \(t-u>0\), eventually \(A\le x^{t-u}\). At all sufficiently large
positive \(x\), multiplication by the positive power gives

\[
G(x)\le x^{1/2+t}.
\]

The coefficient is fixed before its threshold is selected. No uniformity in
\(t\) or \(A\) is required. The generic absorption lemma even permits a negative
amplitude; the actual Perron application supplies a nonnegative one.

For any threshold \(B\), select \(Y\) beyond this eventual onset and
\(\max(B,2)\). Every real point of the complete interval
\([Y,Y^{3/2}]\) then satisfies the inequality. Thus the exact existing contract
is supplied:

\[
\forall t>0\;\forall B\in\mathbb R\;\exists Y\ge\max(B,2)\;
\forall x\in[Y,Y^{3/2}],\quad G(x)\le x^{1/2+t}.
\]

No intersections of arbitrary cofinal sets are taken. The supplier actually
proves an eventual coefficient-one bound, which is stronger than the cofinal
interface needed by the consumers.

### Spectral ending

`riemannHypothesis_compact_windows` applies the unchanged
`riemannHypothesis_of_direct_windows` to `compact_literal_windows`.
Complete-window integration supplies the energy upper bound. The native power
comparison, original cutoff, and C1 contract then pass the contradiction through
the actual generated even/odd trial pair.

### Displacement ending

`riemannHypothesis_compact_displacement` applies the unchanged
`riemannHypothesis_of_direct_windows_via_displacement` to the same supplier.
The quantitative intermediate theorem says that a cofinal bound
\(E(Y)\le C Y^\kappa\), for fixed \(C\) and \(\kappa\ge0\), forces the maximal
zero displacement to be at most \(\kappa/3\). Arbitrarily small window exponents
force displacement zero. The stock RH statement is then recovered from the
native nontrivial-zero carrier.

This ending bypasses the C1/generated-pair terminal chain. It still shares the
compact arithmetic and the supplier's fixed-strip/Perron argument.

## Exact source delta

The following four files are copied byte-for-byte from
`c77d4f30451052bb2b6720275649be43e0762f71`:

| Module | Role |
| --- | --- |
| `DirectWindowContract` | Literal complete-window and cofinal energy interfaces |
| `DirectWindowEnergy` | Integration over one complete supplied window |
| `CofinalEnergyClosure` | Cofinal energy to C1 and actual generated-pair contradiction |
| `DirectDisplacementClosure` | Quantitative displacement bound and conditional stock RH consumer |

Four additive modules provide the repair:

| Module | New result |
| --- | --- |
| `CompactWindowTransfer` | Absorb a fixed amplitude; turn an eventual bound into complete cofinal windows |
| `CompactWindowSource` | Compact/Perron eventual estimate and complete-window supplier |
| `CompactWindowAdapter` | Exact stock RH terminal through the spectral consumer |
| `CompactDisplacementAdapter` | Exact stock RH terminal through the displacement consumer |

These names distinguish the compact/Perron compositions from the historical
original-source candidates. No old proof body or existing compiler pin is
changed to make a new theorem pass.

## Verification design and acceptance

The [compact verifier](../verification/compact-window/README.md) reconstructs
the historical strict stage at its original pin, runs its unchanged source
guard there, and adds the exact authenticated new modules. Clean project
compilation occurs in the pinned Lean 4.35 environment on GitHub-hosted runners.
Isolation is a reproducibility condition and does not require a separate
physical machine or a self-hosted runner.

Each full dependency audit must establish the actual use of the compact
arithmetic, fixed-strip theorem, Perron transfer, and new window bridge. It
rejects prior closed RH endpoints, original large arithmetic-supplier
dependencies, `sorryAx`, and every axiom outside the three permitted logical
axioms. The displacement root also excludes the spectral/C1 terminal chain.

Common and independent jobs must agree on the staged source and complete audit
results. Each terminal gets an exact expected-type consumer, fresh Lean replay,
and independent Nanoda comparison against the stock Mathlib RH proposition.
The two alternate comparisons run as separate mandatory hosted matrix jobs;
each executes its own real-sandbox controls, source build, Nanoda check, and
Lean default-kernel check. Their receipts bind distinct route names and the
exact comparator invocation to the same head/tree/run/attempt.

This split addresses a measured runtime risk. The successful historical
[single-terminal job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/45992350728/job/140664677837)
took 289.6 minutes, including 68.7 minutes after source compilation. An
optimistic sequential pair would take about 358.3 minutes even with complete
reuse of shared compiled objects, leaving under two minutes in the configured
360-minute budget. This is an extrapolation from the old job, not a measurement
of the new pair. Splitting the jobs changes scheduling and receipt aggregation;
it preserves every mathematical module, audit root, compiler pin, and checker.

Missing, skipped, failed, stale, or mismatched evidence cannot qualify the
candidate. Repository generated-state freshness is checked separately through
the unchanged canonical producers.

## Paper correction

The paper must distinguish three mathematical compositions:

| Composition | Arithmetic and transfer | Native ending | Evidence to cite |
| --- | --- | --- | --- |
| Checked historical baseline | Compact weighted arithmetic, fixed-strip zero exclusion, Perron | Eventual energy, C1, generated pair | Exact historical strict run and source pin above |
| Compact window/spectral repair | Same compact/Perron inputs, new eventual-to-window bridge | Cofinal energy, C1, generated pair | This repair's own complete receipts |
| Compact window/displacement repair | Same compact/Perron inputs and bridge | Quantitative displacement | This repair's own complete receipts |

The original pre-zero-exclusion supplier is a separate historical implementation
candidate. It should not be used to explain the dependency structure of the
compact repair. Its source listing or the new consumers' narrow green checks do
not establish its full terminal acceptance.

A manuscript presenting these compact fallback compositions must retain the
arithmetic attribution and state where the fixed-strip and Perron inputs enter. The new
endings provide alternate deductions and a quantitative reusable theorem; they
do not provide independent arithmetic evidence for RH.

## Remaining research question

**OPEN:** derive the untwisted literal-window estimate directly from the shorter
weighted arithmetic bounds while avoiding the existing zero-exclusion/Perron
bridge. The readable 300k edition does not solve that interface problem merely
by being selected instead of the compact edition.

A proposed untwisting argument must control the dependence of the eventual
threshold on the auxiliary character or prime and retain the exact normalizing
constant. Choosing the twist after the evaluation point does not follow from
the existing order of quantifiers. This question is separate from the practical
compact-source repair implemented here.
