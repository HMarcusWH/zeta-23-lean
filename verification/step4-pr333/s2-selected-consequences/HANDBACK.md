# S2 selected fixed-prime Landau — research and implementation handback

**9 December 2026. Disposition: independent S2.04 OPEN; new Lean source UNCOMPILED.**

This is an isolated, additive review tranche based on PR #333 at
`35de178dbbca5700ec884f368ec7849075a296fe`. It contains ten candidate proof bodies,
one new conditional research-target definition, seven independently stated
comparison fixtures, and a raw-probe generator. No original S2 declaration,
frozen fixture, registry, shared analytic source, compiler pin, or manual claim
flag is changed. No RH or supplier admission follows from this handback.

The mathematical audit and source implementation were completed. The required
S2 stock, axiom, closure, independent-repeat, and alternate-kernel qualification
were **not** completed: source staging first encountered a full shared disk,
then the executor repeatedly disconnected and became offline. The successful
checks described below concern source policy and the verifier itself, not S2
proof roots.

## 1. Exact baseline and frozen denominator

| Object | Identity |
|---|---|
| PR head and parent of this review tranche | `35de178dbbca5700ec884f368ec7849075a296fe` |
| PR tree | `d5de256b4896caeb40e51479943992fd6701e4c7` |
| Arithmetic parent | `21d8cd42b40cfd8dfb4e290b28860cb4615c7ca8` |
| Main | `f6471f0e2027e2aaaca1315e0768826ee01e5840` |
| Frozen contracts blob | `35e3a76164f898cb8fac8183827d52e953d46e92` |
| Paper map blob | `e3bdf133614e21017687dc3ea789dee40137ab09` |
| Required compact compiler | Lean 4.35.0, Linux, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Required compact Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

PR #333 was reread at 14:54 UTC (15:54 Stockholm). It remained draft and
unmerged at the same head, with main unchanged. The host Lean 4.33.0-rc2
epoch is separate from the S2 arithmetic replay.

The lane still has exactly four frozen units. The new supporting roots do
not increase that denominator or count as independent supplier solutions.

| Unit | Original root, prefix `Zeta23.Step4Compression.Weighted.S2.` | Disposition in this work |
|---|---|---|
| S2.01 | `entireL_ne_zero_of_selected_prime_upper` | Source/math audit completed. Original conditional statement retained. Stock/type/axiom/closure/kernel qualification not completed. |
| S2.02 | `rh_of_selected_prime_pointwise_supplier` | Source/math audit completed. Exact S2 supplier remains a premise; stock RH conclusion retained. Qualification not completed. |
| S2.03 | `selected_prime_historical_calibration` | Optional historical calibration not run or used as independent evidence. |
| S2.04 | `selected_prime_pointwise_supplier` | Existing body is hybrid; no independent full-range estimate established. Independent supplier remains open. |

The original S201/S202 fixture is
[WeightedExpected.lean](../expected/WeightedExpected.lean), blob
`e734402c1d91a78a59154b7e8b0c5ef22ad2b414`. Its literal declarations are copied
into the new narrow [SupportExpected.lean](SupportExpected.lean), with unrelated
NativePrincipal/Heights imports omitted. Both declaration-text comparisons
passed before the outage; formal comparisons have not run. The original
fixture is untouched.

S2.03 uses a separate calibration epoch and
[HistoricalCalibrationExpected.lean](../expected/HistoricalCalibrationExpected.lean),
blob `96d34d04a30b493975bce8c4c29681fc8dd8a745`.

**Replay gap:** S2.04 is absent from `CANDIDATES.units`. The original replay
selects its target definition through `CONTRACTS.json`. That definition check
does not qualify the theorem body now present in IndependentSupplier.lean.

The packet's suggested s2-calibration workflow, shared worker workflow, and
expected/s2-calibration fixture directory are absent at this head. The actual
orchestration is `step4-pr333-orchestrate.yml` with `prepare_successor.sh`,
`replay_successor.py`, and the fixtures above.

## 2. Original receiver: signs, endpoints and fixed-prime order

Write \(R_d(x)=\mathrm{primeError}(d,18480,x)\). The actual signed residue is

\[
r_d(\rho)=
\frac{\sum_\chi \operatorname{ord}_{\rho}\widetilde L(\chi)
-\sum_\chi \operatorname{ord}_{\rho}\widetilde L(\chi\chi_d)}
{\varphi(18480)\rho(1-\rho)}.
\]

Subtraction takes place after casting the nonnegative orders to the complex
numbers; it is not truncated natural-number subtraction. This agrees with
the explicit-formula coefficients minus untwisted and plus twisted over
\(\rho(\rho-1)\).

The Landau proof needs a nonnegative real residue at **every** real point
\(x>\beta\). Finite-height avoidance with \(T\ge0\) includes the real axis.
For \(\beta<x<1\), it removes all twisted orders and leaves a nonnegative
numerator over the positive denominator \(x(1-x)\). For \(x\ge1\), retained
nonvanishing makes both order sums zero.

At a nontrivial zeta zero, the principal entire L-function vanishes by the
finite Euler-product identity times zeta and the valid regularization away
from one. This direction does not require dividing by an unproved nonzero
Euler product. Its positive order makes the untwisted total positive.
Avoidance at the actual height makes every twisted order zero, so there is
no coincident auxiliary pole. The nontrivial-zero hypotheses exclude zero
and one. The residue is therefore nonzero, contradicting Landau under the
same prime's eventual upper.

S2.02 chooses an intermediate exponent and \(T=|\operatorname{Im}\rho|\)
before selecting the prime, and then applies the actual displacement/stock-RH
conversion. This audit found no mathematical sign or quantifier error in
those original bodies. It is not a substitute for compiler qualification.

Source:
[SelectedPrimeLandau](../../../Zeta23/Step4Compression/Weighted/S2/SelectedPrimeLandau.lean),
[WeightedPoleData](../../../Zeta23/OPICATerminal/Analytic/Weighted/WeightedPoleData.lean),
[OneSidedCriterion](../../../Zeta23Arithmetic/New/Endgame/OneSidedCriterion.lean).

## 3. New conditional source

All ten names below have prefix
`Zeta23.Step4Compression.Weighted.S2.`. Their bodies are present in the
linked files; every new root remains **UNCOMPILED**.

### Five selected-prime consequences

[SelectedPrimeConsequences.lean](../../../Zeta23/Step4Compression/Weighted/S2/SelectedPrimeConsequences.lean)
imports only S2.Targets. Its SHA-256 is
`590066f34436022bfab5d973ae3bd78bacbcbfc308f85b855bccaec330ee520b`.

| Root | Conditional statement |
|---|---|
| `weightedResidue_ne_zero_of_untwisted_zero` | Any untwisted character zero in positive real part has nonzero weighted residue when the same prime avoids all twists there. Both denominator endpoints are excluded. |
| `weightedResidue_eq_zero_of_selected_prime_upper` | A fixed allowed prime, eventual signed upper at \(\beta-1\), and sufficient real-axis avoidance force every residue with real part \(>\beta\) to vanish, at all heights. |
| `untwisted_nonvanishing_of_selected_prime_upper` | The same selected-prime bound excludes every untwisted character zero in the finite band covered by avoidance. |
| `untwisted_nonvanishing_of_selected_prime_pointwise_supplier` | The exact S2.04 proposition implies nonvanishing for every character modulo 18480 throughout real part \(>1/2\). |
| `cofinal_primeError_violations_of_untwisted_zero` | A surviving untwisted zero in the avoided band forces, for every real \(B\), some \(x\ge B\) with \(R_d(x)>x^{\beta-1}\), using the same fixed prime. |

Thus selected-prime supply already has fixed-modulus GRH-strength consequences.
This does not assert GRH for arbitrary moduli, and does not prove S2.04.

### Exact selected-cancellation family

[SelectedPrimeResidueNecessity.lean](../../../Zeta23/Step4Compression/Weighted/S2/SelectedPrimeResidueNecessity.lean)
defines `selected_residue_cancellation_target` and implements
`selected_residue_cancellation_of_pointwise_supplier`. It does not import the
contour construction or the external seven-eighths input.

The target is:

\[
\begin{aligned}
&\forall\,\tfrac12<\beta<1,\quad \forall\,T\ge0,\quad
\exists\,d,\theta:\\
&\quad \mathrm{AllowedPrime}(d),\qquad
\mathrm{TwistsAvoid}(d,\beta,T),\qquad
\tfrac12<\theta<\beta,\\
&\quad \forall\,\rho\in\mathbb C,\quad
\theta<\operatorname{Re}\rho\Longrightarrow r_d(\rho)=0.
\end{aligned}
\]

Necessity applies the **full** S2.04 family at the intermediate exponent
\(\theta\), then weakens avoidance to \(\beta\). A bound at one fixed
\(\beta\) alone does not produce a smaller cutoff.

[SelectedPrimeResidueCriterion.lean](../../../Zeta23/Step4Compression/Weighted/S2/SelectedPrimeResidueCriterion.lean)
implements:

- `selected_prime_pointwise_supplier_of_residue_cancellation`;
- `selected_prime_pointwise_supplier_iff_residue_cancellation`.

Sufficiency retains `SevenEighthsNonvanishing` as an explicit hypothesis,
uses the actual signed residue-cancellation bound, and absorbs its
prime-dependent constant with \(\theta<\beta\). The iff concerns the two
**full exponent/height families**, under that external premise.

This is a narrower direct research interface than requiring cancellation for
every allowed prime. Its actual cancellation premise is still unpaid.

### Two generic controls

[PowerControls.lean](../../../Zeta23/Step4Compression/Weighted/S2/PowerControls.lean)
contains the Mathlib-only candidates:

- `eventual_power_coefficient_one_iff`:
  \((\forall^\infty x,\ Cx^a\le x^a)\iff C\le1\).
- `moving_horizon_parameter_does_not_fix`:
  \((\forall x,\exists d,\ x\le d)\land
  \neg(\exists d,\forall^\infty x,\ x\le d)\).

These are generic counterchecks, not models of the actual prime error.
The local write of PowerControls was interrupted by the outage; its source
was preserved directly in this isolated Git tranche. No local execution of
it is claimed.

## 4. Seven-eighths boundary and failed shortcuts

The current contour candidate
`primeError_bound_of_character_locations` has explicit
`SevenEighthsNonvanishing` and gives

\[
|R_d(x)|\le K_d x^{-1/8}\qquad(x\ge1)
\]

at the closed zero-location bound \(7/8\). The selected-prime receiver
correctly fixes \(d\) first, then obtains its constant and cutoff.
For \(\beta>7/8\), the strict gap absorbs \(K_d\).

At \(\beta=7/8\), that inference fails: \(2x^{-1/8}\) satisfies a constant-two
absolute bound but exceeds the coefficient-one bound for every positive
\(x\). This is a counterexample to generic constant absorption, not a
counterexample to the arithmetic target. The \(\kappa=9/8\) energy endpoint
retains its amplitude and does not supply the coefficient-one pointwise
endpoint. New amplitude or little-o information would be required there.

The following shortcuts were checked and rejected:

- Finite-height twist avoidance supplies no eventual upper by itself.
- At an actual untwisted zero in the avoided band, twisted orders are zero
  and the untwisted total is positive. Direct cancellation cannot erase it.
- Choosing another prime at each real horizon reverses the required
  existential/eventual quantifiers.
- Favorable sampled signs or finite windows cannot establish the eventual
  upper; the cofinal-violation deduction states this obstruction precisely.
- A rich matching-order or all-prime cancellation premise is not made
  independently true by a population/selection wrapper.
- A source filename containing IndependentSupplier does not change provenance.

Source:
[closed endpoint](../../../Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorClosedEndpoint.lean),
[signed cancellation](../../../Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorResidueCancellation.lean).
The external interface preserves the principal-character exception.
[Family 003 source pin](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/003.md)
was read; its theorem was not rebuilt in this work.

## 5. Provenance and dependency costs

The existing S2.04 body calls

~~~lean
m26_selected_pointwise_of_tolerance fixed_prime_tolerance_via_m48_hybrid
~~~

The chain reaches M48HybridNormalization.Data.hybrid_short_index, whose
hard-prime branch calls `exists_indexDvd_Bmu_divisible`. The original source
labels this construction hybrid and retains its attribution. S2.03 separately
uses `Principal.principal_weighted_upper`. Neither route is independent
supplier evidence for this assignment.

The new consequence and necessity bodies use the retained actual
polar/Landau support. The sufficiency body additionally uses the entire
actual explicit-formula/cancellation chain and explicit
`SevenEighthsNonvanishing`. Attribution remains Levent Alpöge / Claude /
Anthropic, upstream `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`.

No full new-root transitive graph was exported, no dependency-count reduction
was measured, and no zero-attributed-origin claim is made. Source inspection
of an import list is not a replacement for the type/value/structural/instance
closure audit.

## 6. Evidence actually obtained

### Hosted baseline source evidence

[Run 48322792001](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001),
attempt 1,
[job 148369593866](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/job/148369593866)
passed source composition at the exact baseline. The complete log was read.
The [13,825-byte artifact](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/artifacts/16295860370)
was downloaded and independently verified:

~~~text
SHA-256 c0cc774c6e9521e79284e10a71571c7800d29a63270b2e9f4f282baca1a9ffb4
~~~

It contains the source receipt/classification and both policy logs:
17/17 normal and 17/17 optimized tests, 8,017 tracked paths, with
`proof_acceptance=false`, `current_compiler_accepted=false`,
`independent_approval=false` and `canonical_admission=false`.
This historical baseline source receipt does not authenticate the new tranche.

The last remote refresh found the exact-baseline
[full replay](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795036),
[shared roots](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795205),
[paper proofs](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322794842),
and [alternate replay](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795318)
queued. The listed alternate jobs are S34S.01 and GWIN.02, not S2 roots.
No hosted exact-baseline S2 proof receipt was observed.

### Local tests completed before the outage

| Executed test | Normal Python | Optimized Python | What it establishes |
|---|---:|---:|---|
| `test_assembly.py` | 6/6 PASS | 6/6 PASS | Existing assembly/source controls |
| `test_replay_checks.py --lean <pinned compiler>` | PASS | PASS | Existing policy and verifier controls |
| Real Lean smoke cases within the latter | 5/5 PASS | 5/5 PASS | Type-checker positive/negative controls, not S2 roots |

The smoke cases tested exact-type acceptance, permitted classical axioms,
rejection of a synthetic untrusted test axiom, wrong proposition rejection,
and rigid-universe arity rejection. They did not compile any S2 proof.

The first authenticated-stage command failed with exit 128 and
`No space left on device` while creating a historical worktree. A retry used
sparse historical worktrees at the exact native/strict/compact/parent/R23
pins, preserving the existing validation logic. All five sparse checkouts
succeeded; execution reached START strict-stage. The executor disconnected
before a final staging result could be read and later became offline.
No completed stage or Mathlib build is claimed. No stale project olean
was counted as new-head compilation.

Local logs were saved outside the repository before the outage. Their final
bytes could not be reread after the executor became unavailable; this report
does not invent hashes or claim that all local logs were exported. The
machine-readable status is [SOURCE_MANIFEST.json](SOURCE_MANIFEST.json).

## 7. Exact fixtures, negative controls and replay

The first four consequence fixtures, fifth consequence fixture, selected
cancellation fixture, and scalar-control fixture were authored independently
before their respective bodies. Every recovered fixture matches its recorded
pre-outage SHA-256. The closed-eighth comparator is a new independent
expression for existing candidates, not a historical preproof freeze.

[generate_probes.py](generate_probes.py) authenticates fixture bytes and
generates raw checks using the existing rigid `intake_successor.challenge`,
kernel inhabitation examples and `#print axioms`. It also generates four
negative exact-type mutations: wrong exponent, missing avoidance, a moving
prime selected separately for each x, and reversed cofinal inequality.
A negative control must fail specifically with the expected type-mismatch
message, not a missing dependency or setup error.

The generator itself is newly prepared source and has **not been executed**.
It does not compile, authenticate a stage, export full dependencies, run an
independent kernel, or grant acceptance. It does not replace existing gates.

After obtaining a freshly authenticated compact stage with the stated pins,
overlay only the reviewed new modules, generate/stage the fixture aliases,
compile their real dependencies, and run each raw probe. Start with
PowerControls, original S2 support, Consequences, then light Necessity.
Run the closed-eighth/criterion group after its actual analytic dependencies.
Then require permitted axioms only, the complete dependency graph and
forbidden-root checks, a genuine independent repeat, and the specified
alternate-kernel exports and controls. Preserve S2.03's separate calibration
scope. Bind all receipts to the actual new commit/tree and staged inventory.

No integration into shared source is made by this tranche. Shared S1-N2
explicit-formula/population sources and the M50 parser were not edited.
Any repair needed there must be coordinated with their owners and reviewed
under the proper source policy.

## 8. Exact remaining mathematical obligation

The unchanged S2.04 target is still:

~~~lean
∀ β T : ℝ, 1 / 2 < β → β < 1 → 0 ≤ T →
  ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d β T ∧
    ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1)
~~~

The new selected-cancellation family in section 3 supplies an exact alternative
research obligation under the explicit contour input. No proof has been
found that produces those primes and their global cancellation. That
arithmetic gap is distinct from the unfinished compiler qualification.
S2.01/.02 support qualification remains required even if S2.04 stays open.

**No status promotion: RH_OPEN / C1_OPEN /
STEP4_INDEPENDENT_SUPPLIER_OPEN.**
