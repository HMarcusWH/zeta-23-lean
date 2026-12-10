# Independent source review: R3 S4 candidates

## Result and limits

**Source review only. No Lean compilation, literal-type comparison, dependency-closure audit, or fresh-kernel qualification passed for these candidates.** This review found no mathematical counterexample, changed quantifier, or visible mismatch between the nine public candidate propositions and their independently frozen fixtures. That is a reading conclusion, not an elaborator result. All nine candidates remain uncompiled in the reported environment.

The reviewer did not edit either candidate, either frozen fixture, any registry, any seal, or another workspace. No reviewer commit, push, shared CI launch, broad download, or full build was made. Following the final instruction, the reviewer did not retry compilation or broader preparation. The only final checkout change was adding the first missing compact-window subtree to this checkout's sparse specification; the tracked working tree remained clean.

Review scope is the assigned R3 S4 lane, based on repository commit `9f62bf89b4e86adcdfea155c2322859bed000bdd`, with parent-authored candidate and fixture work subsequently present. At the final identity check, the local parent branch was at `9f3451e5a729c85b3550183ef269ab6a4d1befab`. This report makes no qualification claim for the independently advanced live PR head `832323de1f765f7a8f703ef5ff3e74a9a7a162e9`.

## Reviewed identities and independent fixtures

The machine-readable record is [independent-review-identities.json](independent-review-identities.json). Both fixture files were compared against the exact blob in their pre-candidate freeze commits; both were byte-identical. All four SHA-256 identities were checked again after the sparse materialization and remained unchanged.

| File, relative to repository | Bytes | SHA-256 |
| --- | ---: | --- |
| `Zeta23Arithmetic/Research/Step4Compression/S4/UniversalSourceDepth.lean` | 8,974 | `933ef49c7217d900fad13fbadef54a1ae79fffe9e67ac9b3a0fd5d3b4b2ad23c` |
| `Zeta23Arithmetic/Research/Step4Compression/S4/CommonScaleBudget.lean` | 10,463 | `8bd9ae06b3d6dbfffb7d8f2209bef4a804cdd2cdd89e5a7e6737cab56e245007` |
| `verification/step4-pr333/r3-s4-20261210/UniversalSourceDepthExpected.lean` | 3,893 | `777a392b659a0d47f8cc092de5190575470fc07e13cfe8f44d276e1113404eca` |
| `verification/step4-pr333/r3-s4-20261210/expected/CommonScaleBudgetExpected.lean` | 2,805 | `f1a91a201c71c6db01bcb16bb074264c6a599043ea4ffacfae97a03e64a6dd60` |

UniversalSourceDepth's expectation was frozen in `d5d0f7e17647278ed8bb3dbdf95ddfe5a73a14a4`; CommonScaleBudget's expectation was frozen in `6bff0f673b8444035bbde51d4a2e942b9af5f254`. The review compared the candidate proposition shapes to these fixtures. It did not substitute a simplified model for either actual proposition and did not generate expectations from the finished candidate statements.

## UniversalSourceDepth.lean

### Actual source and integral-lattice argument

The candidate imports the actual continuation modules `M48PhysicalIndexTransfer` and `M47PhysicalOrbitCore`. Its starting identity is the retained covariance relation

`D.projectedPoincare s = (D.m47RowRep s).comp (D.projectedPoincare 1)`.

The scaled version commutes the rational scalar through the complex-linear row representation. Invertibility of the representation gives equality of scaled source kernels, including the case `q = 0`. No division by `q` or unjustified nonzero premise is needed.

For integral preimages, the candidate also proves actual integral-lattice preservation. The relevant definition of `Data.Θ` is the actual level map composed with the row subtype. The carrier of `integralForms` is the pointwise Weyl-gauge bound. The proof uses `Data.iota_principalRep` to turn the row representation into right translation by `Data.groupLift`, establishes that group lift lies in `Kf`, uses `Kf_le_localLevel`, and applies `weylGauge_mul`. Applying the inverse representation gives the reverse implication. This is stronger than merely observing that the complex row representation is invertible: integral-lattice stability is the necessary additional step, and it is present in the source.

The inspected retained proof `goodProjTranslate_mem_integralForms` follows the same underlying integral-translation pattern. The candidate does not assume that translated image submodules coincide.

### Four public roots

| Root in namespace `Data` | Literal proposition review | Meaning and limit |
| --- | --- | --- |
| `m48_scaled_projected_kernel_eq` | No visible difference from the frozen fixture | At a fixed prime and place, the kernels of the scaled projected source maps at `s` and at `1`, after restriction of scalars, agree. The rational scale may be zero. |
| `m48_physical_source_preimage_eq` | No visible difference from the frozen fixture | At the same scale, place, and twist, the actual integral theta-row submodule has equal source preimages at `s` and at `1`. This is a preimage statement, not an equality of translated image lattices. |
| `m48_marked_universal_source_depth` | No visible difference from the frozen fixture | For the fixed prime, place, full mark, exact retained scale, and integral ramified column, there is a bounded minimal source depth, chosen before all translates and all permitted twists, which clears the projected physical row. |
| `m48_marked_sum_filtration_le` | No visible difference from the frozen fixture | Membership in a tuple-source filtration plus the actual joint sum kernel implies integrality of the lifted scaled finite sum. |

The universal-depth statement fixes the prime and place, full mark, rational scale, and input column first. It defines the marked source lattice from the marked-product image and the `p^jetCeil` contribution, pulls it back to ramified columns, and considers its sum with the identity projected-map kernel. The selected exponent `e` is bounded by `jetCeil`, gives membership in that source lattice plus kernel, and excludes membership for every smaller exponent. The conclusion then quantifies over every translate and every twist satisfying the retained coprimality condition.

Consequently, there is no visible shortcut replacing `exists e, forall s` with `forall s, exists e`. The proof obtains `e` from the retained R2 marked physical-depth bridge at the identity translate and uses the new equality of integral source preimages to transport clearance uniformly. The minimality belongs to the source lattice plus projected-map kernel. It is not a proof that `e` is the least possible physical denominator, nor that it is uniform in places, marks, or input columns.

For the finite-sum root, the map is the genuine sum of the individual translated maps composed with coordinate projections from the tuple space. The source submodule is the product of the marked source submodules, while the added kernel is the kernel of the joint sum. Thus cross-translate cancellation remains represented by the actual kernel. The formulation does not replace that kernel with a sum of per-coordinate kernels, and it does not add independence, finite-generation, or nonempty-index hypotheses. Empty finite sets are covered by the same module construction. The proof establishes integral image of the product source, uses zero image for the kernel, and applies linearity to their sum.

### API and dependency review

No definite API mismatch was found by reading the uses of `Submodule.mem_pi`, `LinearMap.proj`, sum and scalar maps, the inverse representation law, or the let-bound objects shared with the fixture. Their actual elaboration remains untested. In particular, implicit parameters, inferred scalar actions, definitional equality of the let-bound maps, and the exact theorem arguments must still be checked in Lean.

Direct candidate proofs use projected covariance, the integral group-lift action, the retained R2 physical bridge, and module identities. No direct invocation of an old final index theorem, short-forms terminal supplier, prime upper bound, or final conclusion was observed in the new proof bodies. The imported continuation graph does contain retained arithmetic and endpoints, so this source-level observation is not a substitute for the required multi-channel transitive dependency audit.

The file preserves the upstream attribution and Apache-2.0 provenance. It does not claim S4.05/S4.06 or universal M48 closure.

### Scope still open

The candidate removes translate dependence from a per-column integral-preimage test and adds a sound joint-kernel formulation for finite sums. It does not establish a sum-of-depths bound, layer-dimension bound, invariant-factor mass bound, determinant cap, or a DVR/Smith-normal-form structure for `embValRing`. Relations in the physical quotient of a sum of translates can still differ from the per-column behavior. These missing statements cannot be inferred solely from the four proposed roots.

## CommonScaleBudget.lean

### Credit calculation

The candidate imports the actual `M48ServedClearance` continuation. Let `U` denote the nonsplit primes together with the level prime, let `r_l` and `h_l` be the retained and hybrid exponents, and let

`R = sum over U of (r_l - h_l) * log(l)`.

For eligible unmarked scale primes, the retained floor and hybrid ceiling formulas give `r_l - h_l <= 2 * allowedLoss_l - m * collision_l <= 2 * allowedLoss_l`. The eligibility hypotheses also ensure this difference is nonnegative. At ineligible primes the hybrid exponent is the retained exponent, giving zero credit. Since the logarithms are nonnegative, the allowed-loss budget then gives `3 * R <= 2 * budget`.

The retained ramified-prime saving supplies at least `log(d)` credit. The level prime is not a nonsplit prime and receives no extra credit. The three proposed inequalities are therefore `0 <= R`, `log(d) <= R`, and `R <= (2/3) * budget`. The source uses the actual retained formulas and support; it does not replace them with a numerical sample.

### Five public roots

| Root | Literal proposition review | Meaning and limit |
| --- | --- | --- |
| `Data.hybrid_short_norm_with_credit` | No visible difference from the frozen fixture | Generalizes the retained short-vector estimate to any real credit `C` satisfying the scale inequality, with the exponent reduced by `2*C`; it keeps a spanning set of actual integral ramified columns and quantifies over all translates and embeddings. |
| `Data.exists_hybrid_rational_scale_exact` | No visible difference from the frozen fixture | Produces one positive rational scale with the exact logarithmic sum and exact specified local norm at every prime. |
| `Data.m48_hybrid_scale_credit_bounds` | No visible difference from the frozen fixture | Proposes all three actual hybrid-credit inequalities above. |
| `Continuation.m48_served_affordable_rescaling_clearance` | No visible difference from the frozen fixture | A rescaling exponent affordable from the exact credit leaves the stated positive lower bound on the sufficient uniform-clearance exponent. |
| `Continuation.m48_served_integer_rescaling_clearance` | No visible difference from the frozen fixture | Positive integer rescaling with divisibility and logarithmic affordability implies the same residual-clearance estimate. |

The first root adapts the retained hybrid short-norm proof by allowing arbitrary `C` rather than the specific ramified-prime credit. A negative `C` is permitted by its statement; recovering a stronger original cap additionally needs nonnegative credit, as the source comment explains. The algebraic direction of the scale inequality is consistent with the final `-2*C` exponent. The long `grw` chain and its inferred coercions are an unexecuted elaboration pressure point, not a confirmed error.

The exact-scale root produces a single rational `q` before any local norm requirements. It uses the retained exact rational-scale construction on the same support, so the proposition does not switch to unrelated place-dependent scales.

The affordable-rescaling statement is about the served parameters `d = 9239` and `p = 535919`, with natural rescaling exponent `u`. The retained sufficient-clearance lower bound uses coefficient `logB^41 - 1`. Combining `u * log(p) <= R <= (2/3) * budget` with that bound leaves coefficient `logB^41 - 5/3` in the proposed residual inequality.

The natural subtraction is handled by the universally valid inequality `h <= u + (h - u)` rather than an unconditional rewrite of natural subtraction into integer subtraction. Using `log(p) >= 1`, the retained strict lower bound can first be bounded by `h * log(p)`, then by `u * log(p) + (h-u) * log(p)`, and the affordable term can be removed. This argument remains valid in the presence of truncated natural subtraction; it does not require an unstated `u <= h`.

For the integer-rescaling corollary, positivity and `p^u` dividing `c` give `p^u <= c`; monotonicity of the logarithm then gives `u * log(p) <= log(c) <= R`. These are exactly the premises needed by the previous root.

### API, dependencies, and scope

No definite source-level type/API error was found. All five proposition shapes visually match their independent fixtures, but none has been validated by elaboration or a literal-type comparator. Direct proofs refer to retained seesaw/Archimedean bounds, exact rational-scale construction, hybrid-exponent and allowed-loss formulas, and the served clearance lower bound. No direct invocation of an old final marked-index supplier was observed in the new proof bodies. The full imported dependency closure remains unaudited.

The proposed residual bound concerns a sufficient uniform-clearance formula under integer rescaling funded by the exact hybrid credit. It is not an optimum determinant lower bound or an identification of an actual physical lattice with the R2 coordinate sharpness model. It does not refute an existential common-scale theorem, rule out arbitrary rational renormalization, or exclude sharper Archimedean estimates.

## Preparation diagnosis and the completed local repair

The earlier canonical preparation attempt exited 127 after 2.15 seconds because the historical compact stage could not find `verification/compact-window/run.sh`. The unchanged command and output are retained in `qualification/compact-preparation-command.json` and `qualification/compact-preparation.log`. This was a local sparse-checkout omission, not evidence that the file was absent from the source history or that preparation was irreparably blocked.

Following the parent's instruction after the workspace recovered, this reviewer executed only:

```bash
git sparse-checkout add '/verification/compact-window/'
```

Working directory: `/workspace/scratch/f681b5158220/repo`. The command exited 0. It materialized 18 tracked files totaling 57,293 bytes, including `verification/compact-window/run.sh`. The repository status remained clean. The exact materialized paths, SHA-256 values, resulting sparse specification, head, and candidate/fixture identity recheck are in [sparse-preparation-repair.json](sparse-preparation-repair.json).

**Broader preparation was not rerun.** The first identified omission is repaired in our own checkout; this is not a claim that every downstream historical stage is materialized or that canonical preparation now passes.

Source inspection established additional materialization requirements if the full unchanged preparation is resumed later:

| Stage | Additional source requirements observed |
| --- | --- |
| Compact historical stage `699...` | Eight `Zeta23/RHReference` math modules: `DirectWindowContract`, `DirectWindowEnergy`, `CofinalEnergyClosure`, `DirectDisplacementClosure`, `CompactWindowTransfer`, `CompactWindowSource`, `CompactWindowAdapter`, and `CompactDisplacementAdapter`. The script also unconditionally fetches the pinned strict-stage commit. |
| Strict historical stage `75c200...` | `verification/opica-strict-step4/` and its pinned source-policy and compatibility assets; inspected subtree was 11 files and 90,812 bytes. |
| Native R7 stage `7b2414b97...` | `verification/opica-native-terminal/`, the native terminal source, exact repair-manifest paths including its workflow, and the stage's source archive inputs. The inspected verification subtree was 57 files and 1,336,695 bytes. |
| Parent historical stage `4af994...` | `verification/native-three-proof/`, `verification/opica-round7/`, the unified-compression stage overlay and common imports, documentation-combined source policy and its imported graph, and exact policy working-tree paths. The inspected native-three-proof subtree was 18 files and 119,647 bytes. |

These are a diagnosis of the retained preparation graph, not permission to bypass its policies or assertions. No historical source guard was weakened, and the remaining graph was not opportunistically replaced with an alternate dependency stage.

## Separate runtime evidence and qualification status

The earlier narrow R2 qualification work is recorded in [qualification/QUALIFICATION.md](qualification/QUALIFICATION.md) and its JSON receipts. It generated the existing universal-clearance probes, ran the existing finite controls in normal and optimized Python modes, and revalidated an authenticated Lean 4.35.0 runtime. Those results do not typecheck the new R3 candidates.

Two distinct compiler attempts had ended with signal 9 and no object: an independent R2 fixture diagnostic after approximately 33.25 seconds, and the generated Lean-only positive comparator control after approximately 4.66 seconds. The latter stopped the comparator gate before negative controls. The cause of signal 9 was not established; no confirmed out-of-memory diagnosis should be reported. The diagnostic fixture stage did not establish the authenticated stock dependency stage, and no dependency or alternate pass follows from it.

The repaired sparse omission and the observed compiler termination must remain separate in the final narrative. The former was an addressable local preparation defect; the latter remains an observed runtime blocker with unknown cause. Neither permits a source-specific Lean error to be invented. No further compile attempt was made for this review.

The nine new candidate roots therefore still need actual source elaboration, literal type/binder/universe checks against the frozen expectations, axiom checks, the required dependency channels, a fresh-kernel check, and any prescribed repeat/dependency/alternate qualification before they can receive a proof-pass status. This review supplies independent mathematical and source scrutiny, exact candidate identities, fixture provenance, and a recorded correction of the first preparation omission only.
