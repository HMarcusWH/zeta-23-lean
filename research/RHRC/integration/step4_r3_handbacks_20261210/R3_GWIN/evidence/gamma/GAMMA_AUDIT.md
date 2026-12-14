# R3 GWIN: exact Gamma and supplemental qualification audit

## Outcome

No original GWIN root or R2 GWIN supplemental root acquired a new Lean proof
pass in this attempt. The official two-root comparison packet was generated,
the installed compiler runtime passed a complete 12,770-member revalidation,
and the original seven-root qualifier was executed and rejected the current
fixture provenance before any Lean proof check.

The seven original mathematical contracts, the original and supplemental
registries, all fixtures, and all source seals were left unchanged.
`proof_acceptance=false`, `independent_supplier_admitted=false`, and
`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` remain in force.

## Exact source

- Assigned source: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
- Initial live PR successor observed by the parent:
  `832323de1f765f7a8f703ef5ff3e74a9a7a162e9`.
- Local source at the final scope diagnostic:
  `a2e7b4014ce77954071eeb564199c851e6e34153`.
- The executed qualifier and all 22 audited mathematical/fixture files were
  independently compared with their assigned-head Git bytes. They match.
- Full per-file Git blobs, SHA-256, byte sizes, fixture routes and ancestry
  comparisons are in `source-audit/source-audit.json`.

The local successor contains the parent's separate Round 3 work. This audit
does not transfer any earlier receipt to that successor without its explicit
source comparison.

## Reproduced source-specific qualification obstruction

The unchanged analytic qualifier's `scope('gwin-original')` function was
executed through `run_original_scope.py`. It exited normally with code 1 after
0.171310502 seconds, at the exact diagnostic:

```text
ValueError: fixture freeze differs
```

`original-scope.command.json` records the command, source identities and log
digest; `original-scope.log` is the actual raw traceback. The qualifier has Git
blob `84d8ffbd1b71c028eeb6ac6489db1aa03019b592` and SHA-256
`204b212b93e94aae72023b7a6482932099e2b931b0ca17854cc1b1701cd20c07`.

Its source requires each recorded historical freeze to contain exactly the
current reviewed fixture bytes. The current reviewed SHA-256 values all match
`scopes.json`, but four of five files are not identical to their named freezes:

| Fixture | Historical blob | Current blob | Actual delta |
|---|---|---|---|
| WeightedExpected.lean | `9403843394759933cd49683640ab81617c259c76` | `e734402c1d91a78a59154b7e8b0c5ef22ad2b414` | Adds CCM namespace opening; qualifies zetaZeroConfig in the separate S2 declaration |
| AdditionalWeightedExpected.lean | See JSON | See JSON | Identical |
| GammaSuccessorExpected.lean | `6ada124de4f8f16c372fa16c7c52cdd7ae3fa591` | `79d73cab66d5a5f34c3f4d8d7c5da3a50a8bb12c` | Parser spacing |
| GammaOriginalExpected.lean | `c3a4c74d3a3e850a403eeb3261959876cced1fc3` | `44165bfc7081831e41dfa419f6c16939034a2597` | Parser spacing |
| RebaseExpected.lean | `d9bc40a769ca1585dee70c76db52e2efa3f4f3a5` | `b0fb0603c4dbc803f74b70a0e0f0a3ee349935b8` | Adds `open scoped Finset` |

All five named freezes are ancestors of the assigned head. This is a raw-byte
identity contradiction in the current qualification inputs, not evidence that
the GWIN mathematical statement has changed or is false. The source inspection
shows unchanged GWIN01/GWIN07 declaration text and spacing-only Gamma edits;
elaborated equivalence has not been newly checked.

The exact historical and current files are retained in `source-audit/`, with
their full unified differences in `source-audit/fixture_freeze_deltas.patch`.
That patch is diagnostic evidence, not a proposed edit to frozen source.

Central's smallest next action is an explicit authenticated compatibility
binding for the four existing postimages, retaining the original freezes and
exact current bytes. Silently changing the freeze, setting it to null, or
weakening the equality gate would not supply that provenance.

## Fresh execution phases

| Phase | Result | Evidence |
|---|---|---|
| Official gwin-decay probe generation | SOURCE_GENERATED_NOT_ELABORATED, two roots | `../../work/gamma/probes/probe-source-manifest.json` |
| Runtime revalidation | PASS, 12,770 selected members, zero errors | `runtime-recheck/receipt.json`, `runtime-recheck/members.json` |
| Independent fixture with partial inherited caches | Exit 1 before elaboration: missing `Mathlib.Data.Nat.NthRoot.Defs.olean` | `fixture-first.command.json`, `fixture-first.log` |
| Independent fixture with new owned cache | Killed with exit -9 after 28.620432261 seconds; empty log | `narrow-a/commands.json`, `narrow-a/R2Expected.F003.log` |
| R2 candidate compile | NOT REACHED | No receipt |
| R2 exact/binder/axiom consumers | NOT REACHED | No receipt |
| R2 closure and repeat | NOT REACHED | No receipt |
| Original seven-root preflight | BLOCKED_SOURCE_FIXTURE_FREEZE_MISMATCH | `original-scope.command.json`, `original-scope.log` |
| Original seven-root stock/closure/repeat | NOT RUN | No receipt |
| M51 and centering target replay | NOT RUN | No receipt |
| Independent dependency rebuild | NOT RUN | No receipt |
| Alternate target checks | NOT RUN in this subtask | No receipt |

The R2 fixture is the unchanged official independent expectation with SHA-256
`ac7e3f7e31ef5524d79d581813c1ebc792d0c8faeabddf4a55bba0bea68d0100`.
It was independently authored after the original candidate and before its
historical compilation; it is not a pre-candidate historical freeze.

The first cache attempt used read-only inherited object roots and exposed an
actual missing dependency. The second used only the parent's newly acquired
owned narrow cache. The candidate was not compiled before its fixture.

The -9 process result is not a false-proposition rejection. OOM was not
independently established: the cgroup counters were unavailable. At the next
observation, tmpfs used approximately 3.5 GB of 4.9 GB and workspace disk had
approximately 119 MB free. The executor subsequently disconnected and later
recovered with `/tmp` cleared. Earlier persistent raw evidence survived.

The fresh runtime check reused authenticated archive-member digests, not a new
download of the archive. Every installed member and the complete selected
inventory were rechecked against official archive SHA-256
`7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`.
This authenticates compiler files; it is not mathematical dependency rebuilding.

## Seven original contracts: mathematical scope

| Unit | Root | Preserved exact content | Current attempt |
|---|---|---|---|
| GWIN.01 | common_polar_moment_radius | One common 3<R<4 precedes eventual t and every moment order for both functions | Source audited; original scope preflight blocked |
| GWIN.02 | gamma_weight_normalization | Positive real Z=k!/3^(k+1), normalized rate-three Gamma mass one, including k=0 | Same |
| GWIN.03 | gamma_signed_mean_uniform | Finite-k signed integral estimate with factor 3 and fixed X | Same |
| GWIN.04 | gamma_lower_tail_subexp | Actual negative loss on 0<v<t, k=ceil(t²/9), original Z | Same |
| GWIN.05 | gamma_upper_tail_subexp | Actual negative loss on v>t², same k and Z | Same |
| GWIN.06 | exists_window_sub_mul_le_gamma | Uniform late threshold before X in [0,e^t], signed point in [t,t²] | Same |
| GWIN.07 | gamma_second_scale_rebase_receiver | Actual relaxed receiver retains RelaxedAtScale and its arithmetic premises | Same |

The registered GWIN.03 root is a finite-order estimate. Its additional
`gamma_signed_mean_uniform_eventually` consumer supplies the quadratic-order
eventual statement. The two must not be collapsed into one root census.
The original tail roots reside in `OriginalGammaTails.lean`.

The normalized mean is

\[
\frac{\left|\int_{v>0}v^k e^{-3v}(E(v)-XE'(v))\,dv\right|}
{k!/3^{k+1}}\le 3t(1+X)(3/R)^k.
\]

The absolute value stays outside the signed integral. The source supplies no
unsigned energy bound. GWIN.06 uses k=ceil(t²/9) and paid tilt compensators with
rates 6 and 1. Its contradiction budget is qZ/8+qZ/8+qZ/4-qZ=-qZ/2<0.
Source inspection cannot establish exclusion of the old window theorem from
the full transitive elaborated graph; that qualification remains unexecuted.

## M51 and centering

The six generic roots in `M51GammaCore.lean` are separate from the actual three
polar roots in `M51PolarWindow.lean`: `m51_fixed_polar_moments`,
`m51_linear_window_of_polar`, and `m51_original_signed_window`.
Their inherited IsPolar moment input retains Alpöge / Claude / Anthropic and
lsernau/grh-lean attribution. A historical stock pass for the six-core module
is not qualification of the actual polar chain.

M51 fixes R,B,alpha,tau, then chooses K,C, and only then lets T and the
coefficient vary. It uses k=ceil(KT) and [T,CT]. Its construction includes

\[
K=\max\left(1,\frac{\alpha+\tau+\zeta}{\log R-\log3},
\frac{\alpha+\tau+4+\zeta}{\log2}\right),\qquad
C=\alpha+\tau+\zeta+2K+2.
\]

C therefore depends on the fixed parameters. This is not a universal
deterministic 24T statement. Eventual containment CT<=T² gives its quadratic
window. It does not replace the original literal k=ceil(T²/9) tail obligations.

The centering premise has opposite signs: w<=epsilon and -z<=epsilon,
with both samples within delta of the same center v. This yields
|v|<=epsilon+delta. Its diagonal application chooses coefficients 0 and 2,
then transfers the two samples using the oscillation estimate. Both count
and diagonal-window premises remain explicit in the composed generic theorem.

## Handoff

The R2-08.01 and R2-08.02 donor stock/type/axiom/17,214-declaration closure/repeat
receipts remain historical only. No new declaration or original unit is
counted by this audit. The original seven-root preflight defect now has a
reproduced source-specific diagnostic, which must be resolved separately from
the arithmetic APVK supplier and separately from resource recovery.

After central's fixture provenance repair and a complete authenticated compact
stage, rerun the original scope without bypassing the exact comparison or the
required sandbox/checker preflight. For narrow R2 checks, first compile the
unchanged independent fixture in an environment where it finishes, then the
candidate, generated controls and exact consumer; do not infer those phases
from runtime or cache acquisition.

## Recovery addendum — 10 December 2026, 01:56 CET (00:56 UTC)

This addendum records subsequent successful narrow proof checks performed by
the parent after recovery and owned-cache cleanup. It supersedes the earlier
R2 rows marked NOT REACHED for the named completed phases only. All earlier
failure logs and the original seven-root fixture-freeze failure remain valid
historical observations. The preceding source-audit JSON is the earlier
snapshot; it is not silently rewritten as a later receipt.

### R2-08.01 and R2-08.02 now have fresh narrow stock/exact/closure checks

The actual saved command receipts and compiler logs in `../primepowers/` show:

| Step | Result | Duration | Actual evidence |
|---|---|---:|---|
| Original independent R2 fixture, `R2Expected.F003` | Exit 0 | 3.284950 s | `r2-fixture-a/command.json`, `r2-fixture-a/compiler.log` |
| Unchanged `FixedModulusDecay` candidate | Exit 0 | 2.030803 s | `r2-candidate-a/command.json`, `r2-candidate-a/compiler.log` |
| Official generated two-root consumer | Exit 0; exact types, universe arity, binders and axioms accepted | 2.034267 s | `r2-consumer-a/command.json`, `r2-consumer-a/compiler.log` |
| Combined five-root closure export | Exit 0; complete four-channel audit accepted | 29.722507 s | `closure-export-a/command.json`, `closure-audit-a.json`, `closure-a.jsonl.gz` |

The fixture was compiled before its candidate. Its source SHA-256 remains
`ac7e3f7e31ef5524d79d581813c1ebc792d0c8faeabddf4a55bba0bea68d0100`.
The candidate source SHA-256 remains
`0f01a7ef1bc323b4543bdb9217353736bdb821f206358ed037467f6e17c2dd7a`.
The fresh receipts explicitly report unchanged source. This is new execution
evidence on those exact sources, rather than a transfer of the earlier donor
receipts.

Both exact R2 roots printed only `propext`, `Classical.choice`, and `Quot.sound`:

- `Zeta23.Step4Compression.Analytic.GWIN.fixed_power_log_absorption`
- `Zeta23.Step4Compression.Analytic.GWIN.linear_error_not_absorbed`

Their current supported phase is **STOCK_EXACT_PASS plus CLOSURE_PASS within
the narrow diagnostic stage**. Every command receipt still states
`central_compact_stage_qualified=false`,
`independent_dependency_rebuild=false`, `proof_acceptance=false`, and
`independent_supplier_admitted=false`.

### Controls and the combined dependency graph

The actual `../primepowers/controls.json` records seven intended outcomes:
one accepted positive comparator and six correctly rejected negatives.
Wrong proposition, extra hypothesis, implicit binder and universe arity
controls reached their named diagnostics with exit 1. The new arithmetic
packet's WrongSign and WrongDomain controls also reached the intended type
mismatch with exit 1. These last two controls concern the prime-power result;
they do not newly qualify the separate centering theorem.

The combined graph contains **18,698 distinct declarations for five roots**:
the two existing R2 roots above and the parent's three new arithmetic roots.
This is one union census, not five disjoint proof counts, and it is not added
to the historical 17,214-declaration donor census.

| Root suffix | Reachable declarations |
|---|---:|
| fixed_power_log_absorption | 17,211 |
| linear_error_not_absorbed | 16,660 |
| progression_primePower_gap_eq | 16,707 |
| progression_primePower_gap_bounds | 18,306 |
| progression_primePower_gap_vk | 18,695 |

All five roots use the namespace
`Zeta23.Step4Compression.Analytic.GWIN`. The three new roots' exact consumers
passed in `new-consumer-b/compiler.log`, each reporting only the same three
permitted axioms. The earlier `new-consumer-a` attempt remains a preserved
exit -6 with an explicit Lean memory-limit exception; the later retry used
`-M4608` and the identical consumer source. The earlier GWIN fixture exit -9
still has an unconfirmed cause and is not retrospectively reclassified.

The raw exported graph has SHA-256
`389f0d20b3f66769dbad22d007a0888cc5eb61976577f08c96df8f46698afab6`.
Its audited edge counts are 161,191 type references, 287,350 value references,
2,646 structural references, and 124,674 instance references. The existing
auditor resolved the full closure, checked exact root origins and the finite
allowed project-module set, and applied the forbidden-route and allowed-axiom
policy. Required actual inputs include
`ArithmeticFunction.vonMangoldt_apply_prime`,
`ArithmeticFunction.vonMangoldt_nonneg`, `Chebyshev.psi_sub_theta_le`, and
`fixed_power_log_absorption`.

### Boundaries after recovery

| Scope or phase | Updated disposition |
|---|---|
| Two R2 GWIN supplemental roots | Fresh narrow stock, exact type/universe/binder, axiom and complete closure checks passed |
| Three new prime-power roots | Fresh narrow exact consumers and combined complete closure checks passed; detailed mathematics belongs to the parent's handback |
| Original seven GWIN roots | Unchanged: original-scope preflight fails with fixture freeze differs; no new target proof check |
| Actual M51 polar roots | Unchanged: no new qualification in this subtask |
| Actual centering roots | Unchanged: no new qualification in this subtask |
| Fresh A/B repeat | Separate parent-owned phase; no outcome inferred by this addendum |
| Independent mathematical dependency rebuild | Not performed |
| Alternate target kernel checks | No acceptance inferred by this addendum |
| Full fixed-modulus APVK supplier | Still an arithmetic obligation; the prime-power bridge does not prove the prime-distribution estimate |
| Central or scientific admission | False; no original unit promotion |

The original-scope fixture provenance repair remains necessary even though the
separate Mathlib-only supplemental roots now have successful fresh checks.
