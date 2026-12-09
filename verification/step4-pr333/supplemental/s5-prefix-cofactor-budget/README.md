# S5.P mandatory support handback — 9 December 2026

**Scope:** support qualification only. Independent supplier research remains **HELD** under the uploaded assignment.  
**Result:** source audit, historical receipt authentication and finite controls completed; current-head full proof qualification remains incomplete. The three supplemental Lean proof bodies in this branch are **UNCOMPILED** because the executor became unavailable before the pinned compiler could be run.  
**Authority:** review evidence only. No scientific admission or claim promotion.

## 1. Exact base and delivery scope

| Item | Identity |
|---|---|
| Repository / integration PR | [HMarcusWH/zeta-23-lean #333](https://github.com/HMarcusWH/zeta-23-lean/pull/333) |
| Audited base | `35de178dbbca5700ec884f368ec7849075a296fe` |
| Base tree | `d5de256b4896caeb40e51479943992fd6701e4c7` |
| Integration branch | `research/step4-closure-routes-20261201` |
| Main/base branch commit | `f6471f0e2027e2aaaca1315e0768826ee01e5840` |
| PR at readback | Open, draft, unmerged |
| Contract blob | `35e3a76164f898cb8fac8183827d52e953d46e92` |
| Candidate registry blob | `b03f0b74e7a2903e7cf2f03b680c3244828e7fe7` |
| Paper implementation-map blob | `e3bdf133614e21017687dc3ea789dee40137ab09` |

The isolated review branch adds one supplemental mathematical source, an independently authored comparison fixture, its check file, this handback and an evidence summary. It does not replace any existing mathematical source or frozen fixture, and does not change the global registry, source locks, compiler pins, claim flags or hold disposition. The supplement has not been admitted to the composition policy or mandatory proof inventory.

The latest integration-head readback before authoring still matched the assignment baseline. Current full-contract job status was re-read at approximately **15:51 Stockholm / 14:51 UTC**; other job snapshots below identify their own timestamps.

### Compiler epochs

| Scope | Lean | Mathlib |
|---|---|---|
| Original native/generic support | 4.33.0-rc2 | `51e6992efd06126df61a496bebf8f49482a4e129` |
| Compact paper-native-prefix stage | 4.35.0 | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

The separate compact native-prefix job is not the original host-native mandatory support replay. The actual original workflow is `.github/workflows/step4-pr333-orchestrate.yml`, with `prepare_successor.sh` and `replay_successor.py`. P02 belongs to the generic shard; the other original prefix support candidates belong to the native shard.

## 2. What the mathematical audit established

The reviewed source contains implementations for **all eleven mandatory S5.P support/conditional units**, represented by **twelve registered roots**. P08 has two required statements. This is a source inventory, not twelve newly qualified theorems.

The audit examined the current definitions, all fourteen S5Prefix modules, the pertinent actual S5 rate and Type I modules, the candidate mapping and expected types. Eighteen retrieved source files were checked against their Git blob identities. No mathematical defect was found in the reviewed interval, Abel, cardinality, error-exponent or quantifier handling. This review does not replace compiler checking or full dependency analysis.

### Actual interval and endpoint accounting

For the actual cutoff M and cofactor k, the definitions retain

```text
K = floor(X / (M + 1))
L_k = max(M, A/k)
signedPrefix L u = sum over floor(L)+1 <= m <= u of mu(m)
```

The left endpoint is strict and the integer upper endpoint is included. The actual cofactor reindexing has upper endpoint `floor(exp t/k)`. The k=1 term vanishes because `log 1 = 0`. Empty intervals are handled explicitly, and both maxima insert zero.

`actual_cofactor_abel_bound` applies the finite signed Abel theorem to the actual decreasing weights. No global Mertens prefix or unsigned surrogate replaces the local signed sum.

### Same-horizon Mertens transfer

In `MertensBound.lean`, the identity

```lean
signedPrefix_eq_mertens_sub
```

requires `L ≤ u` and identifies the prefix with `mertensSum u - mertensSum (Nat.floor L)`.

The theorem

```lean
prefixMaxAll_le_of_mertens_bound
```

takes precisely:

```lean
admissibleX X
0 ≤ B
∀ n : ℕ, (n : ℝ) ≤ X → |mertensSum n| ≤ B * Real.sqrt n
```

and concludes `prefixMaxAll α X ≤ 2 * B * Real.log X`. Here `admissibleX X` includes `X ≥ exp 4` and `X/(log X)^2 ≥ 2`.

The transfer allows every real α. For each retained k≥2, the proof establishes L_k>0 and

```text
X/k <= L_k (log X)^2
sqrt(X/k) <= sqrt(L_k) log X.
```

Both prefix endpoints are at most X/k≤X, so both applications of the Mertens hypothesis use the same horizon. Inserted zero handles empty maxima.

`cofinal_prefixMaxAll_of_mertens` divides the tolerance between the assumed cofinal Mertens coefficient and absorption of the logarithm. Its resulting horizon works for every α simultaneously. The theorem does not prove that the required Mertens hypothesis holds.

### Maximum-to-quadratic cost

The original quadratic receiver uses the full sum Q of squared normalized prefixes. Its fixed-order prefactor has subpower growth. The maximum receiver instead pays the square root of the number of cofactor cells:

```text
Dlong <= 2 w K_j(w) log X sqrt(K) Bmax
K <= X^α (log X)^(2(1-α)).
```

Consequently the maximum route pays α/2 in the exponent, and 1/(8j) at standard α=1/(4j). A finite maximum cannot be substituted for Q without this cost.

The supplemental source makes this finite conversion explicit. Writing N=card(Icc 2 K), it states:

1. `Q ≤ N * Bmax^2`.
2. Under the existing same-horizon Mertens hypothesis, `Q ≤ N * (2B log X)^2`.
3. If K≤1, then Q=0.

The mathematical proof is direct: every normalized prefix is nonnegative and at most Bmax; square each inequality and sum over the actual cofactor set. For the second result, insert the existing finite Mertens transfer. For the third, Icc 2 K is empty. The exact cardinality is retained, including K=0 and K=1.

These are support inequalities. They do not prove a P11 supplier and do not increase the count of completed frozen units.

### Type I error and quantifiers

The arbitrary-cutoff error pays `max(0, 1/2 - 2jα)`. The strict-slack result requires this exponent to be strictly below the displacement a. The equality case is not inferred from that argument. The standard-cutoff full rate is separately handled by subpower stability, including a=0.

The complete P09 receiver in `CompleteClosure.lean` supplies the actual standard-cutoff rate internally; its contraction premise remains explicit. The older helper with an explicit rate hypothesis remains separately conditional.

Both maximum alternatives preserve one common θ<1 before all selected orders. Each j is fixed before the horizon is selected. The all-α alternative then quantifies each fixed α before its own horizon. No varying θ_j tending to one or horizon-selected j was substituted.

The newer direct-source/fixed-cutoff receiver discussed in the research handover is a separate paper-derived successor. It does not silently replace a frozen P11 variant.

## 3. All eighteen frozen units

All declaration names in this table have prefix `Zeta23.Step4Compression.Native.S5Prefix.`. Source names are below `Zeta23/Step4Compression/Native/S5Prefix/`.

**N:** [historical native stock job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48301199732/job/148296419193), head `14d21102`.  
**G:** [historical generic stock job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48136915887/job/147736901176), head `5693c16f`.

Every row lacks complete current-head proof qualification at the audit cut.

| Unit | Actual candidate or planned target | Source | Disposition |
|---|---|---|---|
| S5.P01 | `causal_green_nonneg_monotone` | GreenPowers.lean | N: historical stock; current qualification pending |
| S5.P02 | `finite_abel_prefix_max_bound` | SignedPrefix.lean | G: historical stock; generic shard |
| S5.P03 | `actual_long_mobius_prefix_bound` | ActualCofactors.lean | N: historical stock; current qualification pending |
| S5.P04 | `long_quotient_le_prefix_quad_and_subpower` | PrefixPrice.lean | N: historical stock; current qualification pending |
| S5.P05 | `long_quotient_le_prefix_max` | QuotientBounds.lean | N: historical stock; current qualification pending |
| S5.P06 | `typeI_cutoff_exponent_tradeoff` | PrefixTradeoff.lean | N: historical stock; current qualification pending |
| S5.P07 | `long_rate_of_strictly_smaller_typeI_error` | StrictSlack.lean | N: historical stock; current qualification pending |
| S5.P08 | `displacement_le_of_prefix_cofinal_tradeoff` + `displacement_le_of_all_alpha_contraction` | MaxTradeoff.lean | N: historical stock; current qualification pending |
| S5.P09 | `rh_of_cofinal_prefix_quad_contraction` | CompleteClosure.lean | N: historical stock; current qualification pending |
| S5.P10::max-unbounded-standard | `rh_of_unbounded_fixed_order_prefix_max` | MaxTradeoff.lean | N: historical stock; current qualification pending |
| S5.P10::max-unbounded-all-alpha | `rh_of_unbounded_fixed_order_prefix_max_all_alpha` | MaxTradeoff.lean | N: historical stock; current qualification pending |
| S5.P11::quad-fixed | `independent_signed_prefix_supplier` | Targets.lean (Prop only) | HELD / OPEN |
| S5.P11::max-unbounded-standard | `independent_signed_prefix_supplier_max_standard` | Targets.lean (Prop only) | HELD / OPEN |
| S5.P11::max-unbounded-all-alpha | `independent_signed_prefix_supplier_max_all_alpha` | Targets.lean (Prop only) | HELD / OPEN |
| S5.P12 | `paper29_to_actual_prefix_transfer` | Planned file absent | Optional / OPEN; target definition also absent |
| S5.P13::quad-fixed | `riemannHypothesis_native_prefix_compression` | Planned file absent | BLOCKED on matching supplier |
| S5.P13::max-unbounded-standard | `riemannHypothesis_native_prefix_compression_max_standard` | Planned file absent | BLOCKED on matching supplier |
| S5.P13::max-unbounded-all-alpha | `riemannHypothesis_native_prefix_compression_max_all_alpha` | Planned file absent | BLOCKED on matching supplier |

The exact frozen denominator is **7 support + 4 conditional + 3 supplier variants + 1 optional source join + 3 terminal variants = 18**.

The assignment's `expected/s5-prefix/ExpectedTypes.lean`, `IndependentSupplier.lean`, `Paper29Transfer.lean`, `Terminal.lean`, and proposed per-lane workflow wrappers are planned anchors absent from this head. Current mapping comes from `CANDIDATES.json`; the actual flat fixture files include:

- `GenericExpected.lean`: P02.
- `NativeMoreExpected.lean`: P01.
- `PrefixActualExpected.lean`: P03/P05 and finite helpers.
- `WindowRateSuccessorExpected.lean`: complete P04.
- `TypeICompleteExpected.lean`: P06–P10, including both P08 statements.

The evidence JSON records the exact FQNs, source files and expected-type names. No absent supplier or terminal was reconstructed merely from a registry name. P12's planned target definition is also absent.

## 4. Current-head CI and historical proof evidence

### Current head

| Gate | Actual result |
|---|---|
| [Source composition 48322792001 / job 148369593866](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/job/148369593866) | PASS_SOURCE_SCOPE_ONLY; 8,017 classified paths; 17/17 normal and optimized policy tests |
| [Full contract replay 48322795036](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795036) | Source job 148369646044 queued; no completed current-head native receipts |
| [Paper native-prefix job 148369606196](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322794842/job/148369606196) | Queued at 15:46 Stockholm readback |
| [Alternate run 48322795318](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795318) | Queued S34S.01/GWIN.02 jobs; these are not S5.P roots |

The source-composition receipt explicitly has `proof_acceptance=false`, `current_compiler_accepted=false` and `canonical_admission=false`. A successful source job does not supply a Lean receipt.

### Historical stock

The native archive [16291459519](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48301199732/artifacts/16291459519) was downloaded and independently rehashed. All 70 per-root logs contain exact-type markers and only the permitted axioms. Five definitions are separate. The prefix contribution is eleven contract roots covering ten units, plus six auxiliary prefix roots. This host-epoch run used Lean 4.33.0-rc2, compiler commit `d8b18978322de05a8f3dba51ef03cf5461676c17`.

The generic archive [16211408194](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48136915887/artifacts/16211408194) contains 42 checked root logs. P02 is its sole prefix root. Its candidate blob is `c8e413c7d84d63fe65a5643ef168262c267300f6`, with expected-source freeze `119d2c12183e7950321e66ae37509a5cae0fa236`.

These two jobs cover all eleven mandatory S5.P units historically. They do not qualify the current base or this supplemental branch. Historical native independent-repeat job 148296419123 and generic independent-repeat job 147736901407 were cancelled.

### Mandatory S5 source joins

The [historical source-join job 148296419211](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48301199732/job/148296419211), [artifact 16292831447](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48301199732/artifacts/16292831447), covers exactly:

- `Zeta23.Step4Compression.Native.S5.native_displacement_eq_terminal`.
- `Zeta23.Step4Compression.Native.S5.native_prime_coefficient_eq`.

Independent archive recount reproduced:

| Measure | Result |
|---|---:|
| Union declarations | 58,395 |
| Type references | 738,330 |
| Value references | 1,328,206 |
| Structural references | 6,110 |
| Instance references | 671,431 |
| Reachable declarations, first root | 58,295 |
| Reachable declarations, second root | 16,172 |
| Unresolved references | 0 |
| Unapproved axioms | 0 |
| Attributed arithmetic origins in these two closures | 0 |

Lean4Lean logs replay 56,936 and 15,454 declarations at checker pin `5518bf83860bab48e8d53f1f447cdd6c50c30c3f`. The driver uses `replayFromFresh`.

The receipt retains `PROVISIONAL_REPLAY_ONLY`, `FRESH_REPEAT_ONLY_NOT_INDEPENDENT_QUALIFICATION` and `proof_authority=false`. Its graph is not the closure of downstream P09/P10. The original candidate `SourceIdentity.olean` is absent from the archive, so its reported object hash could not be recomputed. Source, graph, stage-inventory and available compiler-log hashes were checked.

### MertensBound coverage gap

The historical stage inventory lists `MertensBound.lean`, SHA-256 `06300a5315ece06d61074eab986faffe38cfebeb16c6ecd05fba97384ee7d1fa`. That stock archive has no corresponding module-build log or Mertens root check. Source presence is not compilation.

The separate compact paper-native-prefix group selects `signedPrefix_eq_mertens_sub`, `prefixMaxAll_le_of_mertens_bound` and `cofinal_prefixMaxAll_of_mertens`. Its comparison expands the finite Möbius sum in the hypothesis. Current-head execution remains queued.

## 5. Checks completed in this pass

| Check | Result | Meaning |
|---|---|---|
| `python3 -B verification/step4-pr333/test_assembly.py` | 6 tests OK | Source registration/verifier checks |
| Normal replay-policy checks | 429 PASS | Source/parser/scope/binding controls |
| Optimized replay-policy checks | 429 PASS, identical output | Same controls under Python optimization |
| Finite Abel replay | 78,321 cases PASS | Independent exact-integer V8 transcription |
| Scalar budget replay | 19,683 cases PASS | Independent finite regression |
| Nonmonotone weights a=(1,-1), v=(0,1) | Rejected as required | Necessary monotonicity control |
| Archive recount negative controls | 3 rejections | Unapproved axiom, attributed origin, unresolved edge |

The optimized assembly log could not be separately re-inspected after the outage and is **UNCONFIRMED**, correcting an earlier progress message. The final batched Python-runner output was also not inspected and is not counted.

The 429-check policy output explicitly records `stock_lean_checks=0` and `proof_authority=false`. The V8 runs were not executions of the original Python runner and are not Lean proofs.

Historical stock archives also contain checker-canary receipts with five Lean checks, including positive exact-type consumers and negative wrong-type/universe-arity checks. Their parser rejects custom axioms and `sorryAx`. These retain the historical run scope.

### Runtime failure

The exact host compiler archive was downloaded and its size and SHA-256 matched the official release API:

- Release: `leanprover/lean4:v4.33.0-rc2`.
- Bytes: 574,905,502.
- SHA-256: `48010c7d6264dc992574e9b0e09ece1f9c648e8f5106066b2cdb6834a6a60a6c`.

The executor then became offline before extraction or execution. No new Lean binary was run. The cause of the disconnection was not established. The supplementary proof and comparison files therefore have **zero new stock, axiom, closure or alternate-kernel receipts**.

The new source is written against actual definitions and existing support lemmas, without a fabricated interface. It remains a reviewable uncompiled candidate, including possible elaboration issues. No proof placeholders, new axioms or altered target quantifiers were introduced.

## 6. Supplemental proof and independent fixture

The added source is `Zeta23/Step4Compression/Native/S5Prefix/CofactorBudget.lean`. Its FQNs are:

- `Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_le_card_mul_prefixMaxAll_sq`.
- `Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_le_card_mul_mertens_bound_sq`.
- `Zeta23.Step4Compression.Native.S5Prefix.prefixQuad_eq_zero_of_cofactorCutoff_le_one`.

The companion `S5PCofactorBudgetExpected.lean` was authored separately from the proof. It imports the original Targets, not the candidate, and expands the energy sum, normalized prefixes, all-cofactor supremum and finite Möbius sum. `S5PCofactorBudgetCheck.lean` applies the complete theorem constants to those statements and requests their axioms. Both files are uncompiled and are supplemental review material, not replacements for any frozen expected fixture.

For eventual integration, first authenticate the source stage and pinned imports, compile the actual original dependencies and the new module, then place the expected/check modules on the stage's search path. Require exact type checks and only `propext`, `Classical.choice`, `Quot.sound`; inspect actual four-channel root closures and perform the required independent and alternate checks. A successful narrow build would still not grant acceptance to the whole lane. No such future checks are represented here as completed.

The source imports `QuotientBounds` and `MertensBound`. New finite reasoning uses the existing nonnegativity and maximum-membership lemmas, finite sums and square monotonicity. The conditional corollary retains the Mertens premise. Import names alone do not prove native independence; no new compiled dependency graph exists.

## 7. Exact remaining mathematical obligation

The first fixed-order supplier remains:

```lean
∃ j : ℕ, 1 ≤ j ∧
  ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ B : ℝ, ∃ X : ℝ,
        B ≤ X ∧ admissibleX X ∧
        Real.log (1 + prefixQuad (standardAlpha j) X) /
            (2 * Real.log X) ≤
          θ * Zeta23.OPICATerminal.displacement + ε
```

The target is the full actual sum Q. The alternatives are the two frozen maximum propositions with a common θ<1 before arbitrarily large fixed j, and the original all-α order of quantifiers where applicable.

The newly explicit inequality Q≤N Bmax² does not remove N. With K of order X^α up to logarithms, it reproduces the α/2 price at the quadratic logarithmic scale. A same-horizon Mertens transfer still requires an independent bound on its coefficient or on the actual signed interval increments. None was assumed or established in this support-only pass.

P12 remains optional and no Paper XXIX-to-actual transfer is claimed. The complete native rates, their source joins, all signed charges and source-specific provenance remain required downstream.

## 8. Recomputed evidence hashes and research sources

| Evidence | SHA-256 |
|---|---|
| Current source-composition archive | `c0cc774c6e9521e79284e10a71571c7800d29a63270b2e9f4f282baca1a9ffb4` |
| Current source receipt | `aaa62af2caafff4176b821265d02e252215ad55d2b99d80c33391deb7397dd7a` |
| Historical native stock archive | `7eb1d330228dd5b88604fc34c2401e34b0da3aae191e47117e0cc5c7341608e0` |
| Historical native stock receipt | `31017779bc4d952255ecf82f466c5314dd828f890b93007b1953fcf8e8977804` |
| Historical generic stock archive | `49cccc1abe48763448783e7285b13826afd85407f2ef49d69e8f9fcae7a79db3` |
| Historical source-join archive | `debc9d9eb330240ef5546f603ef20222e3ec99b8ee931ae0ca4e0a63254ab2d4` |
| Source-join closure receipt | `ddbba51bcb133f14e75ad1dc9e88659835aad1bd5da11d497cb50a9973ca8b28` |
| Source-join graph | `446c4e7365f66e1a37aa8de3f68c6d87a55b5d6f6296f65506c56297ce22541c` |

Research references read in this pass:

- [Master revision 2](https://docs.google.com/document/d/1R-Ru1kO-GXyQ3plSmT8zx-G1zppSNEtX/edit), especially native §9 and support/hold boundaries.
- [Reviewed exact specification](https://docs.google.com/document/d/1kcU6n2hIe9GR8Crp_oQG2h9q6bzSy7sk/edit), S5/S5.P and qualification requirements.
- [Native research handover](https://docs.google.com/document/d/16P5VXAm_GVysaPBjaX3Pr0uLmrkhKsRw/edit), including the distinction between original frozen and successor targets.
- [Cross-paper review](https://docs.google.com/document/d/1fwvSBqi381lAyp-XkzpHzKq3mcs_AqpU/edit), retaining the actual signed-observable boundary.
- [Frozen contract registry at audited base](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/verification/step4-pr333/CONTRACTS.json).
- [Actual candidate mapping at audited base](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/verification/step4-pr333/CANDIDATES.json).

Raw downloaded receipts and local recount files were written before the outage, but local export failed when the executor became offline. This branch's evidence JSON is a reconstructed summary of the inspected records, not a substitute for the linked original archives. The supplemental file hashes are the Git blobs in this review commit; earlier local candidate hashes do not identify the later files with added status comments.

## 9. Disposition

No new frozen unit became formally accepted. The support mathematics is implemented in existing source and has historical stock evidence; the current full gate remains unfinished. Three finite helper proof bodies and independent comparison statements are available for review, with their compiler status explicit.

The mathematical supplier gap is unchanged. Current-head source-join, receiver-closure, independent-repeat and alternate-kernel obligations remain distinct. The next verification step is the exact pinned compile of MertensBound and the supplemental module, followed by the required support closures; it is not a request to promote or activate a held supplier.

**RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN. S5.P independent research remains HELD.**
