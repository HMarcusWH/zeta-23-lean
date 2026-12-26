# Mathematical glossary and historical terminology crosswalk

## S5 terminology · 26 December 2026

| Term | Meaning in the [native definitions](../Zeta23/Step4Compression/Native/S5/Targets.lean) |
| --- | --- |
| `S5Abs j` | For every $\varepsilon>0$ and every lower threshold, some admissible $X$ at or above that threshold has $L_j(X)\le X^\varepsilon$, where $L_j(X)$ denotes `longStandard j X`. |
| `S5Contract j θ` | The same cofinal quantifiers, with $\log(1+L_j(X))/\log X\le \theta\,\delta+\varepsilon$ for displacement $\delta$. The [local proof](../research/S5Transfer/S5Transfer/Closed.lean) takes $j=1$ and $\theta=0$. |
| [`Expansion`](../research/S5Transfer/S5Transfer/Moments.lean) | In the separate moment argument, one fixed exponent saving bounds the remainder after the spectral sum, uniformly in the final block for all sufficiently large $N$. |

## November terminology

The definitions and status descriptions below use the 21 November research snapshot. For the later strict, native spectral and native displacement receipts, see [current state](CURRENT_STATE.md). For positive-part energy, cofinal literal windows and maximal zero displacement in the referee edition, see the [journal and companion](../papers/2026-12-04/master/README.md). Papers XXXIV and XXXV also have a [generalized source map](master-paper-generalizations.md).

Version 2 — 21 November 2026 research snapshot. This navigation crosswalk
covers the archived source through the arithmetic frontier and Round 5/6. It is
not a new mathematical specification. This repository's RH attempt and
independent Step 4 estimates remain incomplete.

The project has reused letters and metaphors across different campaigns.
Resolve a label through its dated document, actual source object and exact
theorem before transferring a result. A similar name is not an equivalence.
The [project guide](PROJECT_GUIDE.md) explains the programme in connected prose;
the [framework guide](FRAMEWORKS.md) covers the evidence and governance systems.
Use the [result map](RESULTS_AND_FORMALIZATION.md) for an exact paper/declaration
mapping and [reusable components](REUSABLE_COMPONENTS.md) for applications.

## Mathematical objects and symbols

| Term | Meaning in this programme | Scope to retain |
| --- | --- | --- |
| RH | Every actual nontrivial zeta zero has real part `1/2`. | The 21 November snapshot had no checked RH endpoint. For the subsequent formal checks and manual admission status, see [current state](CURRENT_STATE.md). A theorem with an explicit RH-strength premise remains conditional. |
| `rho` | An element of the repository's actual nontrivial-zeta-zero carrier. | A synthetic off-line atom is a control, not such an element. |
| `lambda = rho - 1/2` | The shifted complex coordinate used by causal Laplace obstructions. | Distinct from a real spectral shift also named `lam` in finite resolvent theorems. |
| `kappa = rho(1-rho)` | The spectral coordinate used by zero profiles and sampling. | It is not the shifted coordinate `lambda`; off-line applications retain their nonreal-domain conditions. |
| `L` | Physical aperture in the canonical finite/contact programme. Some later arithmetic notes use `L` for an integer denominator cutoff. | Resolve the local definition; neither is automatically the observation time `T`. A scale change needs its adapter. |
| `K` | Finite Fourier cutoff for the actual canonical matrix/carrier. | It is not a common global cutoff for every aperture unless the theorem says so. |
| `Theta` | The actual supremum of nontrivial-zero displacement from the critical line. | The [native cuts](../Zeta23/OPICARound2/NativeCuts.lean) relate `Theta=0` to RH; they do not prove it. |
| `beta` | Often an exponent with `0 < beta < abs(Re(rho)-1/2)` in the Step123 producer. | The walkthrough's `alpha,beta` instead name two real ground energies locally. Other source multipliers also use Greek letters. Read the declaration. |
| Physical carrier | The actual finite function/subspace with inherited inner product, parity, boundary and pole-neutral constraints. | An arbitrary coordinate space with a convenient norm is not automatically the same carrier. |
| Complete canonical form | The unchanged canonical Weil form with pole, Archimedean and all active prime-power contributions and its correct normalization. | A principal minor, source term or diagonal-correction-free proxy needs a proved bridge. |
| Complete corrected source | The source functional after the actual neutral compression, retaining its output correction. | A source-only kernel statement cannot omit the transferred operator output on a general Schur witness. |
| `D` in parity transport | The actual invertible even-to-odd index map, with its genuine adjoint in the odd orientation. | Generally nonunitary; distinct from cutoff inclusion and from differential-operator notation. See [neutral geometry](../Zeta23/CCM/CanonicalPoleNeutralGeometry.lean). |
| Ground / bottom | The least Rayleigh energy and corresponding genuine eigenmode on the specified physical carrier. | A D05 negative Schur witness is not automatically that eigenmode. Its normalized energy can bound the bottom. |
| Shared negative ground | Equal even and odd bottom energies, both negative, at the same `L,K`. | Strict below-opposite-spectrum formulas do not cover this branch. |
| Same-state / same-source | A proved lineage connecting the same selected packet and its mathematical views. | Track aperture, cutoff, phase, normalization and maps. The views may contain different vectors. |

The actual [Step123 producer](../Zeta23/ExceptionalZero/Step123OutputProducer.lean),
[corrected intertwining](../Zeta23/CCM/CanonicalPoleNeutralIntertwining.lean) and
[ground adapters](../Zeta23/OPICARound4/NativeWitnessCosts.lean) are primary
definition/type references for these distinctions.

## November arithmetic and finite structures

| Term | Definition or role | Scope to retain |
| --- | --- | --- |
| Moment slice | A specified even/odd subspace of the physical pole-neutral carrier, with extra centered-moment constraints | The lower bound controls every vector in the entire slice using the physical norm. See [MomentSlices.lean](../Zeta23/OPICARound4/ArithmeticFrontier/MomentSlices.lean). |
| Quartic detector cutoff | The literal `originalDetectorQuarticCutoff L` used by the frontier's slice contracts | A different cutoff needs a theorem connecting its carrier and estimates. |
| Fixed-rate floor | Error allowance `C * exp(alpha * L)` below zero for an entire slice at every sufficiently large aperture | The rate is fixed before its constant and eventual threshold. See [GrowthClosure.lean](../Zeta23/OPICARound4/ArithmeticFrontier/GrowthClosure.lean). |
| C1 / SB | Cofinal vanishing-error slice bounds / one cofinal semibound | Parity can vary between selected apertures, but one parity must cover every vector at a given state. Both contracts are RH-equivalent in [ZeroFreeFloor.lean](../Zeta23/OPICARound4/ArithmeticFrontier/ZeroFreeFloor.lean). |
| PG / SE | Fixed-parity polynomial / fixed-parity subexponential slice bounds | PG fixes one exponent; SE fixes the parity before every positive rate. Their equivalences do not prove the arithmetic bounds. |
| Zero-strip rate ladder | For `a >= 0`, displacement at most `a` is equivalent to the stated bounds at every rate strictly above `a` | The strict margin is part of the theorem. It does not give the endpoint rate or an unconditional improvement. |
| Parity seed | Fixed centered-coefficient coordinates for a physical moment slice | The coordinate chart is generally nonunitary. [Round 5](../Zeta23/OPICARound5/ParityMomentBridge.lean) gives an exact algebraic sequence, not an energy-sign transfer. |
| Native cell / whole shell | The actual arithmetic cell and complete terminal-shell geometry used by a chosen Round 6 reduction | Retain the specified labels, endpoints, normalization and all cells required by that route. See [NativeCells](../Zeta23/OPICARound6/PrimeFactorPaths/NativeCells.lean) and [NativeGeometry](../Zeta23/OPICARound6/PrimeFactorPaths/NativeGeometry.lean). |
| Survivor charge | Signed charge of the population left after the route's prescribed removals | The total removed population and both signs affect the remaining charge. |
| Spent partner | A partner consumed by a matched removal and therefore also absent from the surviving population | Deleting only the designated target changes the source accounting. See [paid partner graphs](../research/RHRC/integration/opica_round6/evidence/step4-nested-cuts-2026-11-20/PAID_PARTNER_GRAPHS.md). |
| Opposed product | `4 * max(e,0) * max(-o,0)` for real centered even/odd counts | Its error relative to `max(e-o,0)^2` is bounded by `(e+o)^2`; finite sums of the error require nonnegative weights. See [ParityDeficitProduct](../Zeta23/OPICARound6/PrimeFactorPaths/ParityDeficitProduct.lean). |
| Complete stopping cut | A selection covering every branch of the finite tree after the allowed delay | [StoppingAlgebra](../Zeta23/OPICARound6/PrimeFactorPaths/StoppingAlgebra.lean) relates complete covers to its value and the high-path alternative. Selecting only favorable branches is not a complete cut. |
| Fixed origin / averaged origin | Observation at the required arithmetic starting point / observation averaged over starting points | An average bound needs a separate valid transfer to control the chosen origin. |
| `X` in final arithmetic routes | Native cutoff/horizon for the growing family | Its allowed values, weights, shells and fixed tolerance precede the cofinal choice. Read the selected route's definition. |
| `B` in the late paper routes | Supremum of real parts of nontrivial zeros | Distinct from the shifted displacement supremum and from matrices also called `B`; normalization and factor-two rates must be read locally. |
| Paper-route validation | Formal validation of the complete growing-horizon transfer from an arithmetic target to the source criterion | `PAPER_ROUTE_VALIDATION` is distinct from the independent upper bound in the [Round 6 register](../research/RHRC/integration/opica_round6/CONSTRAINTS.json). |

### Quantifier patterns

An **eventual** assertion has a threshold after which every allowed state obeys
the bound. A **cofinal** assertion provides a suitable state beyond every
requested threshold. For a predicate `P`, the patterns are:

| Pattern | Meaning |
| --- | --- |
| `exists R, forall x >= R, P(x)` | Eventual: every later allowed state |
| `forall R, exists x >= R, P(x)` | Cofinal: arbitrarily late allowed states |
| `forall epsilon > 0, exists C, forall R, exists X >= R, P(epsilon,C,X)` | A cofinal tolerance-dependent bound whose constant is fixed before the requested lower horizon |

These patterns explain the vocabulary; each actual theorem adds its carrier,
cutoff, positivity and source hypotheses. Choosing a new constant after the
horizon can weaken the statement. Choosing a different parity for every vector
can weaken an entire-slice statement. A finite list of successful cutoffs
establishes neither an eventual nor a cofinal asymptotic claim.

A fixed sieve cutoff and a moving sieve cutoff can also produce different
observables and diagonal energies. Refer to the source definition before
transferring a bound between them. The [final project-guide walkthrough](PROJECT_GUIDE.md#round-6-from-finite-identities-to-the-signed-upper)
shows how these distinctions enter the Round 6 routes.

## Current Steps and Paths

| Current label | Mathematical role | Primary explanation |
| --- | --- | --- |
| Step 1 — fingerprint | An actual hypothetical zero yields a source-visible obstruction with correct multiplicity. | [Steps account](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#3-what-steps-13-now-contribute) |
| Step 2 — no-hide | Canonical scales and generation prevent evasion of every detector. | Same account; [complete output](../Zeta23/ExceptionalZero/Step123CompleteOutput.lean). |
| Step 3 — synchronized tracking | Preserve source/state lineage and its quantitative information through actual transformations. | Same account; [follow-up consumers](../Zeta23/OPICAFollowup/Consumers.lean). |
| Step 4 — independent contradiction | Independently establish a restriction conflicting with the generated obstruction. | [Closure obligations](../research/RHRC/integration/opica_round4/CLOSURE_OBLIGATIONS.json); premises remain OPEN. |
| Modern Path A | Complete signed arithmetic upper, or a source-matched positive-observation comparison with full costs. | [Path A](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#path-a--complete-signed-arithmetic). |
| Modern Path B | Actual source-specific causal approximation, raw or through the specified fixed filter. | [Path B](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#path-b--source-specific-causal-approximation). |
| Modern Path C | Full continuous contact/exterior energy, or the distinct original-detector complete Schur loss. | [Path C](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#path-c--full-continuous-contact-and-original-detector-energy). |
| Modern Path D | Actual finite pole-neutral first-negative/contact problem and its source-specific exclusions. | [Path D](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#path-d--finite-pole-neutral-first-negative-contact). |

The routes are alternatives that can compose through proved adapters. Their
letters do not identify a required conjunction or prove logical independence.

**A-X / B-Y / C-Schur** name the older exact output cuts. A-X is the original
prime field's all-positive-damping L2/integral condition; B-Y is the original
completed input's all-positive-damping range-closure condition; C-Schur is the
original detector's complete source-matched upper. See
[STEP4_CUTS.json](../research/RHRC/integration/post290/STEP4_CUTS.json) and
[the conditional consumers](../Zeta23/ExceptionalZero/Step4OutputSufficiency.lean).
The later [NativeCuts.lean](../Zeta23/OPICARound2/NativeCuts.lean) proves the
original A-X/B-Y conditions RH-equivalent. The new undamped causal probe target
is explicitly different from the old completed input.

## Historical Tracks, Pairs and routes

This table preserves the source vocabulary. Historical routing statuses are
checkpoint observations, not instructions to restart those campaigns.

| Historical label | Located meaning | Relationship to today's labels |
| --- | --- | --- |
| Legacy CI Track A | Source/ground bounds, positive base and propagation modules. | A workflow grouping, not modern arithmetic Path A. |
| Legacy CI Track B | Canonical Schur certificate, mode tails and uniform domination. | A workflow grouping, not modern causal Path B. |
| Legacy CI Track C | Full-space source bridge and spectral characteristic/Xi identification. | A workflow grouping, not modern contact Path C. |
| Legacy CI Track D | Quantitative detector visibility and exact obligation bindings. | A workflow grouping, not modern finite no-exit Path D. |
| October 12 requirement Track B | First-negative propagation in the inherited requirements vocabulary. | Maps mainly to modern C/D concerns, not causal B. |
| Historical 4A / 4B / 4C | Arithmetic / analytic / structural campaign grouping recorded by the Round 2 source crosswalk. | Retain that document's formulas and scope; no letter-based identification with modern Paths. |
| Pair A | Canonical trajectory/contact-orientation incompatibility; later representation-engineering variants were consumed or downgraded. | Historical FB-05 pair, not modern Path A. |
| Pair B | Negative-index separation versus localized critical-line sampling/frame rigidity. | Historical alternative incompatibility family; not causal Path B. |
| Pair C | A local first-bad/contact event versus short-window zero rigidity. | Historical FB-05 pair, not the full definition of modern Path C. |
| Pair D | Same-state two-parity squeeze; later narrowed to canonical arithmetic. | Related ancestry for parity reasoning, not an automatic identification with every modern Path D construction. |
| Pair D0 / D1 / D2 | Generic structural lane / arbitrary-vector complete-functional geometry / retained negative-root secular locus. | Subdivision within historical Pair D, not Round 3 D01–D05 or a CI lane. |
| R001 | Exceptional-zero amplification: exact filtered zero growth versus a matching prime-side upper. | An older registered route. Its scalar prime-upper closing condition is RH-equivalent. |
| R002 | Multi-probe tomography and Gram/operator negative-index observables. | An older registered route with a masking/visibility problem; its smooth-taper family is not generically the canonical CCM family. |
| R003 | CCM bridge and subsequent canonical finite-carrier, parity, source and first-contact programme. | The main historical source lineage for much of the current finite geometry. It is not a synonym for one modern Path. |
| Route M | Literal-tent explicit-formula extension through smooth mollification and separately justified channel limits. | A proved infrastructure lineage, not an open modern terminal route. |
| Isolated “Route A” | Ambiguous without its source. A located post-285 usage means the F04-curvature comparison, paired there with a source-moment Route B. | The older A paired with Route M has no unique mapping established by this crosswalk. **UNRESOLVED** until its dated source is identified. |
| Bird / Fish / birdfishie | Informal incompatible-constraints imagery in the same-state programme. | No unique separate Bird/Fish objects were recovered from the inspected sources. Do not identify them with Paths A/B or specific theorem premises. |
| `CanonicalLocalBirdfishie` | A specific F04/local prime-free curvature and contact-frontier module. | Read its local bounds and branches; the name does not denote a universal RH contradiction. |
| Riemann Wearing Glasses v2 | Exact spectral, carrier, source and arithmetic coordinates of one canonical finite Weil object. | Coordinate changes expose structure; they do not create independent information. |

Sources for the historical mappings:

- [Actual legacy closure workflow](../.github/workflows/rhrc_closure_campaign.yml)
  and [taxonomy warning](../research/RHRC/integration/opica_round2/paper/ROUND2_POSTGREEN_V2_1.md#23-a-naming-trap-to-avoid).
- [Round 2 source crosswalk](../research/RHRC/integration/opica_round2/PAPER_CROSSWALK.json)
  for requirement tracks and historical campaign vocabularies.
- [FB-05 incompatibility programme](../research/RHRC/FB05_INCOMPATIBILITY_PROGRAM.md)
  and [R003 Pair D subdivisions](../research/RHRC/routes/R003_ccm_bridge/README.md#pair-d0--generic-structural-lane).
- [Route registry](../research/RHRC/routes/ROUTE_REGISTRY.json),
  [R001 guide](../research/RHRC/routes/R001_exceptional_zero/README.md),
  [R002 guide](../research/RHRC/routes/R002_multi_probe/README.md) and
  [R003 guide](../research/RHRC/routes/R003_ccm_bridge/README.md).
- [Route M assembly](../Zeta23/CCM/DictionaryTentEFExtension.lean),
  [historical Route M record](../research/RHRC/RESEARCH_LEADS_LEGACY_FULL_THROUGH_110.md#p-routem--literal-tent-explicit-formula-extension)
  and [post-285 local Route A/B comparison](../research/RHRC/integration/post285/FALSIFICATION_REPORT.md#m63-the-two-contact-identities-at-the-k--2-near-contacts-step-100).
- [Local Birdfishie module](../Zeta23/CCM/CanonicalLocalBirdfishie.lean) and
  [Glasses v2 programme](../research/RHRC/routes/R003_ccm_bridge/POST_247_RIEMANN_WEARING_GLASSES_PROGRAM.md).

## OPICA rounds, continuation stages and D01–D05

| Label | Located scope | Do not confuse it with |
| --- | --- | --- |
| Original OPICA | `Zeta23.OPICA`: typed obstruction transport, rates, observations and independent-constraint interfaces. | The later follow-up or an RH proof. |
| Follow-up paper Round 1 / Round 2 | Internal groups of the paper formalized under `Zeta23.OPICAFollowup`. | The later repository namespace `Zeta23.OPICARound2`. |
| Continuation Stage N | A dated implementation/evidence checkpoint inside the follow-up campaign. | A mathematical round or a percentage of RH completed. Later intake records can supersede its operational status. |
| Repository Round 2 | `Zeta23.OPICARound2`: delayed causal probe, approximation, Gram/error budgets and finite certificates. | Internal Round 2 of the follow-up paper. |
| Round 3 | `Zeta23.OPICARound3`: simultaneous negativity and actual newborn-state integration. | A proof of an independent source exclusion. |
| Round 4 | `Zeta23.OPICARound4` plus governed composition/evidence runtime. | A replacement for the original contracts or a complete theorem-discovery procedure. |
| Arithmetic-frontier increments and paper rounds | Subpackages under `OPICARound4/ArithmeticFrontier` and dated research notes, including internal round 7/8 notes | Later repository namespaces with similar numbers, or automatic proof of the bounds being formulated |
| Round 5 parity bridge | File `Zeta23/OPICARound5/ParityMomentBridge.lean`; declarations in `Zeta23.OPICARound4.ArithmeticFrontier` | An energy isometry or independent sign estimate |
| Round 6 | `Zeta23.OPICARound6.PrimeFactorPaths` plus the finite arithmetic and paper-route constraint records | Formal validation of every growing-horizon paper reduction |
| R3-D01 | Eventual even-or-odd negative cover under an actual off-line zero. | D02's simultaneous state. |
| R3-D02 | Cofinal both-parity negativity at one aperture and common cutoff. | A result from separate cofinality alone. |
| R3-D03 | Local continuous negative frames and interval-specific margins. | A global uniform cutoff, interval width or margin. |
| R3-D04 | First simultaneous neutral-negative cutoff and exhaustive regular/resonant newborn transition. | A theorem excluding either transition. |
| R3-D05 | Construct the actual newborn witnesses and their complete corrected source/output identities. | A claim that the witness is already a normalized ground eigenvector. |
| D1–D4 closure nodes | Round 4's alternative typed leaves: all-ray, negative-ground, joint-index and direct eventual restrictions. | The original R3-D01–D05 roots or historical Pair D subdivisions. |

Use the [follow-up paper contract](../research/RHRC/integration/opica_followup/paper/OPICA_Final_Followup_Paper_Contract_2026-10-21.md),
[continuation guide](../research/RHRC/integration/opica_followup/continuation/2026-10-22/README.md),
[Round 2 guide](../research/RHRC/integration/opica_round2/README.md),
[Round 3 root inventory](../research/RHRC/integration/opica_round3/PUBLIC_ROOTS.json),
[Round 4 handover](../research/RHRC/integration/opica_round4/INTEGRATION_HANDOVER.md)
and [closure-node register](../research/RHRC/integration/opica_round4/CLOSURE_OBLIGATIONS.json)
to resolve exact objects. Root names and counts are not a novelty measure.

## CI lanes and evidence words

A **lane** is an evidence-producing job group with a declared source identity
and scope. It is neither a mathematical Path nor a historical Pair.
The [current workflow contract](../research/RHRC/integration/opica_round4/WORKFLOW_CONTRACT.json)
and [exact acceptance inventory](../research/RHRC/integration/opica_composition/accept.py)
define the lane names, rather than this glossary.

| Current lane vocabulary | Role |
| --- | --- |
| CONTRACT | Static source, schema and inventory checks. |
| PARENT_REGRESSION | Preserve the frozen parent result on its declared historical scope. |
| CURRENT_COMPATIBILITY | Check inherited formal interfaces on the actual current source. |
| COMPOSITION_FORMAL / SEMANTIC_NEGATIVES | Check generated terms and independent consumers; reject the intended stronger or wrong applications. |
| FRAMEWORK_ADAPTERS / PROVIDER_SELECTED | Check scoped integration and the selected external provider interfaces. |
| REPLAY_CAMPAIGN / GENERATED_STATE | Reconstruct the declared runs and generated products with their identities. |
| MATHEMATICAL_SUPPORT | Check the new supporting declarations and their actual assumptions. |
| SOURCE_NUMERICS | Produce independently checked finite arithmetic dispositions. |
| ACCEPTANCE | Independently combine the required lane evidence; it is not its own upstream input. |

**PROVED** refers to an exact accepted declaration and its hypotheses.
**DERIVED** is a consequence not separately formalized. **LEAD / HYPOTHESIS**
is an unproved route. **EXPERIMENTAL SIGNAL** is scoped numerical/search
evidence. **OPEN** means not established. A failed, missing, pending or skipped
gate remains that disposition; a regression replay preserves its previous result.
An interval certificate, a Lean theorem, release acceptance and independent
human review have separate authority. The [agent instructions](../AGENTS.md)
give the continuing post-green research and claim-firewall rules.
