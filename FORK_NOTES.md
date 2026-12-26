# Fork history and provenance

## Sources for the 26 December S5 build

[The transfer](research/S5Transfer/README.md#provenance) includes the import closure of four OpenAI tensor theorems and the finite solvers used by the Riemann Encabulator. It reuses Zeta23’s own OPICA code. [Source revisions and file hashes](research/S5Transfer/sources.json), the [tensor license](research/S5Transfer/OAI/LICENSE), and the [Encabulator license](research/S5Transfer/replay/LICENSE) and [notice](research/S5Transfer/replay/NOTICE) travel with the code. The comparison in [Tensor.lean](research/S5Transfer/S5Transfer/Tensor.lean) adapts OpenAI’s argument. The local build has no runtime dependency on either project’s repository.

## Earlier editions

The [4 December 2026 referee edition](papers/2026-12-04/master/README.md) and
[revised paper collection](papers/2026-12-04/README.md) follow the
[21 November research archive](docs/RESEARCH_ARCHIVE_2026-11-21.md). Use the
[project guide](docs/PROJECT_GUIDE.md) for the argument,
[result map](docs/RESULTS_AND_FORMALIZATION.md) for individual contributions and
[reusable components](docs/REUSABLE_COMPONENTS.md) for another application.

| Provenance | Where to inspect it |
| --- | --- |
| Inherited Zeta23 results and supporting mathematics | [UPSTREAM_README.md](UPSTREAM_README.md), [inherited formalization metadata](formalization.yaml), [UPSTREAM_AUDIT.md](UPSTREAM_AUDIT.md), source-file headers, [LICENSE](LICENSE) and [NOTICE](NOTICE) |
| Fork's RH-directed constructions and later arithmetic | [Repository map](docs/REPOSITORY_MAP.md), [integration packages](research/RHRC/integration/README.md), original declarations and package contracts |
| Written manuscripts | [Latest editions and dated archives](papers/README.md#latest-editions), [4 December manifest](papers/2026-12-04/MANIFEST.json), [original 21 November manifest](papers/MANIFEST_2026-11-21.json) |
| Formal and research evidence | [AUDIT.md](AUDIT.md), [result/evidence map](docs/RESULTS_AND_FORMALIZATION.md), original receipts and finite input records |

The [arithmetic port notice](Zeta23Arithmetic/PORT_NOTICE.md) identifies the
compact upstream revision. Its [original guide](Zeta23Arithmetic/GUIDE.md)
uses upstream paths such as `src/Statements.lean` and describes the upstream
GRH endpoint. In this fork the arithmetic estimate is supplied by
[ArithmeticOnly.lean](Zeta23Arithmetic/New/ArithmeticOnly.lean) and specialized
to the principal character in [NativePrincipal.lean](Zeta23Arithmetic/NativePrincipal.lean).

The 21 November archive left independent Step 4 estimates open. The 1 December
workflow checked the two native endpoints using the credited arithmetic input.
Both receipts record formal validation PASS and project admission PENDING.
Cite the source and checked revision for the result you use. [Route evidence](verification/README.md)

The dated account below remains historical. Its former active-PR instructions,
theorem anchors and pending-work labels must be read at their original
checkpoints. The [current verification guide](docs/CURRENT_STATE.md) supplies the current
human reading route, and [AGENTS.md](AGENTS.md) governs changes to the source.

<details>
<summary>Historical Control-v2 snapshot: frozen PR #287 scope</summary>

This preserved machine block is a historical receipt, not current PR routing.

<!-- RHRC_CURRENT_STATE_BEGIN -->
## Current RHRC state

THEOREM AUTHORITY
- merged theorem authority = PR #287
- validated final head = 40495f39b7510b49a7fe3493b42d9fe3880d6d22
- merge commit = ecc6450f28eb6aed944bda8fe9a09296d033fc3e
- tree = a105ffd52c96cd0c39712dcdba45e967282efc9d
- status = MERGED_GREEN_THEOREM_STATE
- PR #275 full-space small-aperture coercive base = PROVED
- PR #276 exact legal successor ground >= 1 on 0 < L <= 1/512 = PROVED
- fixed-N production continuity = PROVED_MERGED_PR_278
- same-N off-line-zero contact = PROVED_MERGED_PR_278
- PR #284 compressed contact calculus = PROVED_MERGED_PR_284_C2_AND_INHERITED_FIRST_VARIATION; F04_PAIR_BALANCE_AND_FRONTIER_PROMOTED_AFTER_MERGED_PR_287
- PR #285 post-284 source-inertia package = PROVED_MERGED_PR_285
- PR #287 post-285 M70-M77 build = PROVED_MERGED_PR_287
- PR #272 CofinalCanonicalArithmeticCertificates <-> Mathlib RiemannHypothesis = PROVED / AUDIT-ONLY
- RH = OPEN

CURRENT RESEARCH FRONTIER
- current candidate PR = #NONE / NO_OPEN_CANDIDATE_PR
- candidate theorem-validation head = NONE
- candidate theorem-validation status = NONE
- merged experimental research evidence = PR #273 / CERTIFIED_CURRENT_PRIME_GROUND_RESPONSE
- fixed-N sign opposition = PROVED_MERGED_PR_277
- global ground propagation strength = RH_SUFFICIENT_AUDIT_PROVED_PR_277
- uniform domination strength = RH_SUFFICIENT_AUDIT_PROVED_PR_277
- active obstruction = OBS-060_GROUND_SPECTRUM_FIRST_CROSSING_BARRIER
- active subobligation = OBS-060O_CONTACT_CONDITIONED_PRODUCTION_SATURATION_EXCLUSION
- F04 production derivative authority = PROVED_MERGED_PR_287
- M74 canonical secular instantiation = PROVED_MERGED_PR_287
- next research target = POST285_CANONICAL_SECULAR_RAY_PRIME_FREE_F04_AND_FULL_ARITHMETIC_SOURCE_INEQUALITY
- required new information = INDEPENDENT_FULL_ARITHMETIC_SOURCE_RESTRICTION_ON_THE_RESOLVENT_SELECTED_CONTACT_RAY
- RH-sufficient terminal formulations are not counted as independent sub-RH progress

FRAMEWORK / GRAPH STATE
- PR #270 = FFBBP 1.7 / OoL-MVS 2.7.7 framework architecture authority
- post-#276 exactified source-only theorem/lemma roots = 711
- post-#276 FFBBP source-only module cohorts = 212
- post-#276 OoL theorem-value-erased frontier contacts = 522
- post-#276 RHKG relations = 311826
- framework output -> Lean theorem authority = FORBIDDEN

RESEARCH / CONTROL FIREWALL
- latest independent bounded research evidence = PR #223
- merged first-contact atlas evidence = PR #273 / EXPERIMENTAL_SIGNAL_ONLY
- frozen Control-v2 semantic authority = PR #117
- selected formal first break = E4A4-SCHUR-FB-05 (historical/frozen control semantics)
- R003 phase = DISCOVERY
- confirmatory execution = NOT AUTHORIZED
- terminal claim = RH_OPEN
<!-- RHRC_CURRENT_STATE_END -->

</details>

<details>
<summary>Preserved historical account and checkpoint wording</summary>

The dates, counts, active-PR labels and next steps below belong to their original checkpoints.
Use the dated navigation above for the repository-wide reading path.

# Fork notes — RHRC current state through merged theorem PR #272 and framework PR #270

<!-- OPICA_AGENT_NAVIGATION_2026_10_22 -->
## Current fork navigation — 22 October 2026

The active OPICA work is draft PR #294, following accepted parent PR #293.
Read the [continuation guide](research/RHRC/integration/opica_followup/continuation/2026-10-22/README.md),
[documentation and evidence index](research/RHRC/integration/opica_followup/continuation/2026-10-22/DOCUMENTATION_INDEX.md),
[current root ledger](research/RHRC/integration/opica_followup/continuation/2026-10-22/ROOT_LEDGER_100.json) and [current module status](research/RHRC/integration/opica_followup/continuation/2026-10-22/MODULE_STATUS.md).
Use the current-stage handover and exact source/evidence links from those pages;
check the live head and actual CI before asserting current acceptance.

The target remains 100 roots / 28 acceptance units. The ledger separates
historical source-bound results, narrow local gates, candidates and absent
implementations; current aggregate/release acceptance remains OPEN.
The generated Control-v2 block and dated current/next wording below retain their
historical authority scope. They do not describe current PR routing or accept
the child package. Frozen specifications define obligations; live exact-source
compiler/CI evidence determines what is proved. Graph/framework views do not.

RH, Step 4 and the independent closing inequalities remain OPEN.

---

> **RH remains OPEN.**



## Post-#247 programme override

PR #246 and PR #247 supersede older "current", "next", and candidate labels below. Historical sections are retained as provenance unless this override explicitly reactivates them.

The active research interpretation is **Riemann Wearing Glasses v2**: one canonical Weil object is viewed through exact spectral, carrier, source and arithmetic coordinates. Coordinate changes do not create information; they are used to expose a nonvacuous arithmetic/analytic law on unconditional objects. Residual-state-only compatibility laws cannot count as new closure information merely because they are renamed: #247 proves residual-state exclusion itself is RH-equivalent.

Canonical post-#247 programme: research/RHRC/routes/R003_ccm_bridge/POST_247_RIEMANN_WEARING_GLASSES_PROGRAM.md. Frozen post-green deltas: RESEARCH_LEADS_POST_247_GLOBAL_BOTTOM_GLASSES_DELTA.md, OBSTRUCTION_LEDGER_POST_247_DELTA.md, and DEAD_ROUTES_POST_247_DELTA.md.

**Claim firewall:** RH remains OPEN.

## Post-#247 fork note

#246 changed the terminal arithmetic question from an unnamed "last lemma" to an exact weighted-von-Mangoldt remainder criterion and simultaneously proved the obvious universal formulations RH-equivalent. #247 then moved the same arithmetic failure onto the true globally aligned ground trial and attached the even/odd/tie branch geometry to that state.

The fork now treats the next problem as **unconditional ground-spectrum dynamics**, not as another renamed universal residual closure.


## Post-#237 fork note

The active Pair-D branch is now a real transfer-coefficient problem rather than a free complex-phase problem. Pair B remains the strongest explicitly maintained independent fallback. Pair A's old representation-engineering sequence remains consumed/down-ranked, but the mathematical possibility of a genuinely new same-state invariant is not declared dead. Zero-shift, resonance and high-order Riesz remain secondary theorem inventories/suppliers rather than untouched fallback programs. **RH remains OPEN.**


## Post-#231 current-state override

PR #231 proves the generic correction/source-coupling bridge, its production-channel
rewrite, the exact Gamma shell balance, and the retained factor-preserving source
balance. On the selected-even / odd-good retained branch, the existing source
nonvanishing theorem cancels the source factor and gives the exact same-state
balance
`q - J = M4 - S*C`.

PR #231 does **not** prove alpha reality/sign, a sign for the source coupling,
canonical simultaneous odd-bad exclusion, odd-selected closure, parity-complete
retained-state exclusion, negative-root exclusion, the terminal Mathlib RH seam,
or RH.

The #231 workflow harvest completed 11/11 attached workflows green on the exact
validated head `f9623be705955bd98ef563aa75d3244712009cac`. Latest independent
research evidence remains PR #223; Control-v2 semantic authority remains PR #117.

The next theorem target is `RETAINED_CROSS_PARITY_SOURCE_GRAM_DISK`: use
good-sector Gram control only as an intermediate bridge, then compose it with
the #231 same-state source balance. The required new information is
`GOOD_SECTOR_GRAM_CONTROL_COMPOSED_WITH_RETAINED_SOURCE_BALANCE`.
A proof of `canonicalOneStepDomination` obtained merely by restating successor
positivity is not by itself independent FB-05 information.

Detailed post-green pass:
`RESEARCH_LEADS_POST_231_SOURCE_BALANCE_DELTA.md` and
`OBSTRUCTION_LEDGER_POST_231_DELTA.md`.

Any older "current", "next", or routing labels below this override are historical
snapshots unless re-established above.

```text
ACTION_REGISTRY.current_frontier
  = frozen PR #117 control-semantic frontier

CONTROL_STATE.active_research_route.next_research_target
  = current descriptive research operation
  = RETAINED_CROSS_PARITY_SOURCE_GRAM_DISK
```

## Post-#229 current-state override

PR #229 proves the generic correction-functional Riesz representation
`chi(y) = <R b,y>/<c,c>` and the exact alpha/Gamma mixed-resolvent corollaries.
It does **not** prove that alpha is real, positive, or sign-controlled.

The next theorem target is `CROSS_PARITY_CORRECTION_SOURCE_COUPLING`: formalize
the derived bridge `star (1-alpha) * <c,c> = cubicShellCoupling (R d)`, rewrite
it through the production canonical source channels, and then derive the
retained source-balance identity under an explicit nonzero source moment.
Those statements are **OPEN / NEXT**, not theorem authority yet.

The #229 workflow harvest completed 13/13 green jobs. Latest independent
research evidence remains PR #223; Control-v2 semantic authority remains PR #117.
OBS-059I, simultaneous odd-bad exclusion, odd-selected closure,
parity-complete retained-state exclusion, the terminal Mathlib RH seam, and RH
remain OPEN.

Detailed post-green pass:
`RESEARCH_LEADS_POST_229_RIESZ_DELTA.md` and
`OBSTRUCTION_LEDGER_POST_229_DELTA.md`.

Any older "current", "next", or routing labels below this override are
historical snapshots unless re-established above.

## Historical post-#227 fork settlement

A fork at current `main` inherits the #226 predecessor-correction theorem and the #227 one-coefficient transfer stack. The formerly independent alpha/Gamma correction channels have collapsed to one coefficient; the remaining high-information question is the generic Riesz representation of the correction functional and then canonical control of its mixed resolvent pairing.

The #205 generic simultaneous-bad countermodel still blocks geometry-only closure. PR #223 remains the latest bounded Arb research evidence. Control semantics remain frozen at PR #117. RH remains OPEN.


**Historical opening snapshot through PR #201:** theorem authority PR #184; research evidence PR #201; control semantic authority PR #117.

## Preserved history

- PR #186: `DOMINATION_SIGNAL_MIXED`; broad universal remainder domination falsified in its tested scope.
- PR #190: `JOINT_EXACT_VECTOR_SEPARABLE` / `JOINT_THRESHOLD_SIGNATURE_SEPARABLE`; all 127 nonempty frozen selector subsets insufficient in ambient normalized algebra.
- PR #192: canonical production realizability Layer 0 -> Layer 5; `EXACT_TWIN_SURVIVES` in early layers, one specific reflected witness `EXACT_TWIN_EXCLUDED_BY_IDENTITY`, general reflected class still `UNRESOLVED`.
- PR #193: `TRAJECTORY_RIGIDITY_UNRESOLVED`; positive exact centers were not promoted to finite-width monotonicity. **Do not infer this from points.**
- PR #195: `PARTIAL_TRAJECTORY_ORIENTATION`; exact `J' = o''e - e''o`, 48 `J_POSITIVE`, 48 `J_UNRESOLVED`, `63/64`, historical `global_positive_hull = false`.
- PR #197: the unique `MAX_CELL_BUDGET` leaf is evaluated once with unchanged A/B/C; completed cover becomes `GLOBAL_MONOTONE_ORIENTATION`, uniform `J_POSITIVE`, certified fraction `1`, `global_positive_hull = true`, `bounded_distinct_aperture_twin_exclusion = true`.
- PR #199: exact #197 replay plus source-mechanism audit; both the four-way and collapsed pole/direct-arch/prime representations classify `SOURCE_DECOMPOSITION_DEPENDENCY_UNRESOLVED`. Direct bounded `J_POSITIVE` is unchanged.
- PR #201: upstream cancellation-preserving pairing `D = pole + prime_signed`, `A = direct_arch_signed` is performed at `M,M',M''` level before parity restriction/transport. Paired reconstruction passes, direct `J_POSITIVE` remains intact, but `0/49` paired source sums certify positive and `49/49` remain unresolved. Final disposition: `DISCREPANCY_REPRESENTATION_DEPENDENCY_UNRESOLVED`; `selected_uniform_lock_group = null`; `NO_UNIQUE_PRIMARY_LOCK`.

## Historical route after PR #201

The canonical Q14 bounded sign-recovery problem is complete at research-certification level. Two successive mechanism-attribution strategies are now consumed:

```text
#199 source-separated interaction graph
  -> SOURCE_DECOMPOSITION_DEPENDENCY_UNRESOLVED

#201 cancellation-preserving discrepancy/direct-arch graph
  -> DISCREPANCY_REPRESENTATION_DEPENDENCY_UNRESOLVED
```

The next action is therefore **not another linear source regrouping**, more precision, or a wider Q/N/K/parity search. The route should preserve the assembled canonical parity object and test a higher-level exact composite identity.

`(o/e)' = J/e^2` and `(log(o/e))' = J/(oe)` remain DERIVED reformulations under `e,o>0`; simply restating the known #197 `J_POSITIVE` certificate as ratio monotonicity would add no mechanism.

The first composite candidate should have a frozen exact-center kill-switch and then, only if it survives, reuse the exact #197 49-leaf partition at 384 bits with no new adaptive budget.

## Claim firewall

The #197 result remains rigorous bounded research on the exact frozen Q14 domain. PR #199 and PR #201 do not downgrade it; they classify two mechanism representations as dependency-unresolved. Neither result is arbitrary-Q canonical injectivity, FB-05 closure, negative-root exclusion, or RH. Theorem authority stays #184 and the production theorem interface still includes `M~(t)=-tI+R~(t)`.

## Historical post-#203 state

PR #203 is now the latest merged research evidence:

```text
head = c8196830a8b49e657b28d36b364e1cff68c568d6
merge = ab660e812a78d482145eadc3e42d186a63fa812b
tree = 7360e366fe8d623ef63ca902c23522bb72935848
COMPOSITE_PARITY_GAP_PATTERN_FALSIFIED
center_kill_switch_survives = false
full_cover_executed = false
completed_leaf_count = 0
PATTERN_FALSIFIED_BEFORE_FULL_COVER
```

The preregistered composite signs `E > 0`, `G > 0`, `G' >= 0`, `E' <= 0` fail the six-center gate. No post-hoc sign rescue, extra precision, extra depth, or 49-leaf execution occurred. The repaired executable contrast still validates exact rational geometry and independent `O-E` reconstruction, so the negative mechanism result is implementation-clean.

Pair-A representation engineering is therefore **CONSUMED / DOWNGRADED** as the default tactic. Pair D — the same-state two-parity squeeze — is now the highest-information next research route; Pair B — negative-index versus localized critical-line sampling rigidity — is secondary. The selected first break remains `E4A4-SCHUR-FB-05`.

Theorem authority remains #184. **RH remains OPEN.**

## Historical post-#205 state

PR #205 is now the latest merged research evidence:

```text
head = 73b78297da54b9f5b2d47584a8033356a6b2e2a8
merge = deaa69ae190ada511cf8228f174846184673ff3a
tree = 3d715612eabf25a9056ab84b0c5e968f71354666
PAIR_D_GENERIC_SIMULTANEOUS_BAD_COUNTERMODEL_CERTIFIED
```

The exact executable C1 fixture has `N=2`, `K=3`, even/odd predecessor forms `70` and `10`, exact negative successor witness energies `-130` and `-410`, and selected even compressed root `-13/42`. The operator is reversal symmetric and has zero centered-index commutator, but `canonical_realizability = false`.

Therefore generic predecessor positivity + parity/boundary-flat/shell geometry + reversal symmetry + centered-index displacement structure do **not** exclude simultaneous even/odd successor badness. The generic Pair-D structural lane is consumed. Pair D remains active only as a **canonical-arithmetic** route: a successful exclusion must use a property of the actual `canonicalSourceMatrix` that C1 does not satisfy.

`sourceMoment <-> M4` canonical-state rigidity and the odd-selected first-bad branch remain OPEN. Pair B remains secondary. The selected first break remains `E4A4-SCHUR-FB-05`; theorem authority remains #184; **RH remains OPEN.**

## Historical post-#207 theorem state

```text
THEOREM AUTHORITY = PR #207
validated theorem head = 7e186ede13beece95e8a08b2449cd3accbe5b2f5
merged theorem commit = 76cf4e3b5ef4b7ab904a861b6d4cb01fdcd8d0e0
validated theorem tree = d6509407cc7b667b0ff3e7faab2acd525ae32db9

LATEST RESEARCH EVIDENCE = PR #205
research disposition = PAIR_D_GENERIC_SIMULTANEOUS_BAD_COUNTERMODEL_CERTIFIED
```

PR #207 spends genuinely canonical source arithmetic and proves the retained even-selected odd-good branch:

```text
evenShiftedSourceMomentMomentFour_re_pos_of_even_of_not_oddBad
evenShiftedMomentFour_ne_zero_of_even_of_not_oddBad
evenShiftedMixedSourceSeventhJet_ne_zero_of_even_of_not_oddBad
oddBad_or_sourceMomentMomentFour_re_pos_of_even
```

So `re(star(sourceMoment) * M4) > 0`, `sourceMoment != 0`, `M4 != 0`, and the mixed seventh source jet is nonzero on that branch. The simultaneous odd-bad branch remains OPEN and the odd-selected first-bad branch remains OPEN.

No unconditional `sourceMoment -> M4` theorem was proved. The proposed generic defect-versus-`M4` falsifier is **SUPERSEDED / UNNECESSARY** as the next gate, not falsified. The next high-information theorem extraction is quantitative coercivity,

```text
-lam * ||Dv||^2 <= re(star(sourceMoment) * M4),
```

then composition with the #163 mixed-jet/Riesz boundary package. Pair B remains secondary. `E4A4-SCHUR-FB-05` remains the selected first break; **RH remains OPEN.**

## Historical post-#209 theorem state

```text
THEOREM AUTHORITY = PR #209
validated theorem head = a6f0e5d3db988eeaf3ed54cf283f85b8d23f5392
merged theorem commit = e029af769e01a547ebbc6ed045509bb2cbdd6cff
validated theorem tree = 6a75278ebf3f2bd19a77419238872cb81835ec13

LATEST RESEARCH EVIDENCE = PR #205
research disposition = PAIR_D_GENERIC_SIMULTANEOUS_BAD_COUNTERMODEL_CERTIFIED
```

PR #209 closes the previously derived coercivity extraction and proves on the retained even-selected odd-good branch:

```text
-lam * ||Dv||^2 <= re(star(sourceMoment) * M4)
re(star(sourceMoment) * mixedSeventhJet) < 0
R8 = R9 <-> endpointScalar(L,8) = 0
```

The retained fork is now

```text
odd successor bad
OR
re(star(sourceMoment) * mixedSeventhJet) < 0.
```

`OBS-059Q` is CLOSED / PROVED BY #209. The active sub-obligation is `OBS-059I`: an independent complete canonical functional incompatibility on the same retained state. The simultaneous odd-bad branch, odd-selected first-bad branch, endpoint-scalar sign, negative-root exclusion and RH remain OPEN.

Pair B remains secondary. `E4A4-SCHUR-FB-05` remains the selected first break. **RH remains OPEN.**

## Post-#211 fork-state addendum

```text
THEOREM AUTHORITY = PR #211
validated theorem head = 704a69e41871269814ba091e9476fe76b2d09844
merged theorem commit = dd42e6368e48957c9922a9e917e10f60a2582b9f
validated theorem tree = a735f6149aeaa9f8358394c33fd6dcee8062f68e

LATEST RESEARCH EVIDENCE = PR #205
CONTROL SEMANTIC AUTHORITY = PR #117
terminal claim = RH_OPEN
```

PR #209 remains the source of quantitative Pair-D coercivity and strict sourceMoment/seventh-jet anti-alignment. PR #211 proves that the exact source moment is the complete functional `Λ_L(h_v)` of the same `quadraticNormalSourceAtom` whose seventh jet appears in that anti-alignment.

The retained fork is now representable as

```text
odd successor bad
OR
re(star(Λ_L(h_v)) * h_v^(7)(0)) < 0.
```

This does not close OBS-059I. The representation prerequisite is CLOSED / PROVED BY #211; the next theoremization target is `SOURCE_COORDINATE_KERNEL_FOR_COMPLETE_FUNCTIONAL`; the required independent incompatibility remains OPEN.

R003 remains `DISCOVERY`; no action scores, first-break IDs, claim IDs, route digests or confirmation permissions change. **RH remains OPEN.**

## Post-#213 theorem-authority synchronization

```text
THEOREM AUTHORITY = PR #213
validated theorem head = 703c3764a7d35aa4801e791a1929efa54c2533a1
merged theorem commit = ee341a6071d177c75bbea0a5f92ebe3b3bb16696
validated theorem tree = db00686b2bbb821adb857e5c68f422d19c4f91cd

LATEST RESEARCH EVIDENCE = PR #205
CONTROL SEMANTIC AUTHORITY = PR #117
terminal claim = RH_OPEN
```

PR #209 remains the provenance of quantitative Pair-D coercivity and strict anti-alignment. PR #211 remains the complete-functional interface milestone. PR #213 proves the exact complete physical/source-coordinate kernel and the retained source-kernel anti-alignment rewrite.

```text
SOURCE_COORDINATE_KERNEL_FOR_COMPLETE_FUNCTIONAL
  = CLOSED / PROVED #213

OBS-059I
  = OPEN / ACTIVE

next research operation
  = EXACT_KERNEL_ADVERSARIAL_FALSIFICATION
```

The next research lanes are SIGN, MAGNITUDE, and DUAL / GRAM / EXTREMAL GEOMETRY.

Same-observable firewall: existing `CanonicalPolePrimeRiesz` results act on `sourceAtomRealEnergy`; #213 acts on `quadraticNormalSourceAtom`. Direct composition is not established.

No claim IDs, action scores, first-break semantics, route digests, or confirmation permissions change. **RH remains OPEN.**

## Post-#215 fork

The live even-selected Pair-D fork is now read as:
```text
selected even negative root
  -> odd bad
     OR
     odd good + #209 compulsory source/M4 coercivity
               + exact #213 complete source functional
               + old same-root cross-parity secular transfer
```

PR #215 says only that arbitrary vectors on the full frozen K=3 even carrier admit both signs. Therefore the surviving information must come from retained root/eigenvector/secular dynamics, first-bad ancestry, zero-shift branch response, or resonant structure.

Contact-locus substitution is not licensed without a same-state bridge. Simultaneous odd-bad and odd-selected branches remain open. **RH remains OPEN.**


</details>
