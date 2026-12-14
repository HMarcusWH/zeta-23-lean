# R3-03 S34+ — affordable selected-family exceptional-place index

**Research handback · 10 December 2026**

## Result and authority

This delivery supplies a new distribution-sensitive selection criterion on the actual short-row carrier, a complete paper proof of the corresponding finite minimum-cost formula, and eight proposed Lean roots connecting a two-tier version to the literal selected-index/exact-short receivers. It does **not** construct an affordable selected family for every admissible datum. The remaining arithmetic statement is a bound on the ranks of explicitly defined low-depth subfamilies.

All eight new Lean roots are **`CANDIDATE_UNCOMPILED`**. The first existing scalar fixture was killed before candidate checking; the new generic fixture stopped on a missing dependency. No new root passed exact-type comparison or full qualification. No original unit is promoted.

`proof_acceptance=false`; `independent_supplier_admitted=false`; `original_units_promoted=0`.
The campaign status remains **`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN`**.
The original denominator remains **186 units / 136 expectation files / five registries**, with 17 units owned by S34+. The eight proposed roots form a separate research population.

## 1. Exact source, isolation and replay

| Identity | Value |
|---|---|
| Assigned base | `9f62bf89b4e86adcdfea155c2322859bed000bdd` |
| Assigned tree | `5065d9c3573765299fa37fc03ae72edc8f6b9a4d` |
| Isolated branch | `research/step4-r3-s34plus-20261210` |
| Delivered source head | `fd74c56f6ba3dc0b8279d1cf2ad1465ebcf3015a` |
| Delivered source tree | `968cd04df37083389eb6a6886393529695a7432d` |
| Local compare range | `9f62bf89b4e86adcdfea155c2322859bed000bdd..fd74c56f6ba3dc0b8279d1cf2ad1465ebcf3015a` |
| Patch SHA-256 | `cff4c5bda671894de8f947827f5a783e62cb5b9cb06f6d8d580483458c314ea0` |

The isolated branch is local and is delivered through the complete patch and Git bundle. There is no claimed public donor branch or remote comparison URL. The bundle preserves the three independent fixture commits and the later candidate commit, with the assigned base as its prerequisite. Central can inspect the complete history without relying on this transient checkout.

The patch adds 12 paths. A fresh, separate Git index was populated from the assigned base; `git apply --cached --check`, actual application, and `git write-tree` all succeeded, reproducing the exact delivered source tree. All **8,409 baseline tracked paths** retain their modes, object types and blobs. No existing source, original fixture, registry, source lock, source seal, workflow, PR333 branch or main branch was edited by this delivery. These are source-integrity checks, not Lean proof checks.

At the recorded live readback, PR333 was open, draft and unmerged at `832323de1f765f7a8f703ef5ff3e74a9a7a162e9`, four commits ahead of the assigned base. Main was `f6471f0e2027e2aaaca1315e0768826ee01e5840`. The comparison had eight paths: S3 `SourceMatch` and seven policy/test paths. `SourceMatch` was absent from the selected-actual static import cone. This does not certify declaration-level noninterference or transfer qualification to a later head. The evidence records the observation time; these are observed statuses, not a promise about subsequent CI activity.

The assigned-head run `48434335384` and observed newer-head run `48439190711` exposed only queued composition jobs and no artifacts. No selected proof receipt was observed. No CI was dispatched, rerun or cancelled.

## 2. What the new mathematics establishes

Fix one datum, one rational scale `q`, one translate set `t`, and a finite set V of actual short projected rows constructed from the existing short column carrier. Every candidate retains the original integral-ramified membership and the sharp ordinary norm at every embedding. For each non-level exceptional prime p, choose a natural exponent e_p(z) that clears the actual row z **before every place and every allowed twist**. Existing unmarked clearance proves such an exponent exists, but does not estimate its distribution across rows.

Assign the single combined weight

\[
c(z)=\sum_{p\in\mathcal E\setminus\{N\}}e_p(z)\log p.
\]

The selected rows are chosen once using this combined weight. The level term `L_N(t)` is then charged once. Each exceptional-prime matrix clears the same rows; other eligible primes use the existing identity receiver.

Let R(u) be the dimension of the span of candidates of cost at most u. For the distinct cost levels `0=lambda_0<...<lambda_m`, the paper proof gives the exact finite formula

\[
\min_{\substack{B\subseteq V\ \mathrm{independent}\\|B|=n}}
\sum_{z\in B}c(z)
=\sum_{j=0}^{m-1}(\lambda_{j+1}-\lambda_j)\,(n-R(\lambda_j))_+.
\]

The proof uses elementary extension of an independent set through nested cost filters and a finite telescoping identity; it assumes no unproved exchange theorem. Appendix A gives the complete derivation, actual-carrier construction, quantifier order and edge cases.

With `n_0=ceil_N((1-4/b^2) rowDim)`, the exact remaining sufficient arithmetic criterion is

\[
L_N(t)+\sum_j(\lambda_{j+1}-\lambda_j)(n_0-R(\lambda_j))_+
\le 5\,\mathrm{rowDim}\log(1+b^2)\,\mathrm{budget}.
\]

This is a precise cost/coverage statement on the actual row set. It removes the finite simultaneous-selection and matrix-bookkeeping tasks from the missing arithmetic estimate. No bound of this strength on the actual rank profile has been proved in this delivery.

The proposed Lean implementation formalizes the simpler full-span two-tier criterion: if F is a shallow subset of E, with ranks r and R, shallow cost at most tau and all-row cost at most H, a basis can be chosen with cost at most

\[
r\tau+(R-r)H.
\]

The source constructs an actual selected prefix from those original rows and feeds the literal condition `L_N(t)+r tau+(R-r)H <= C_D` to the exact-short receiver. It does not formalize the rank-truncated multi-level optimum. The full-basis criterion can be more expensive than selecting only n_0 rows; its scope is explicit.

The optimum above is for the fixed finite pool, fixed level charge and tested rowwise diagonal certificate. A different short basis, pruning unused translates, quotient pivots or non-diagonal local matrices may be cheaper. Failure of this criterion is **not** a lower bound for arbitrary `IndexLe` or a disproof of the desired supplier.

## 3. New Lean source and independent comparisons

All roots below have namespace `Zeta23Arithmetic.Research.Step4Compression.S34Plus` and remain `CANDIDATE_UNCOMPILED`.

| ID | Root | Contribution |
|---|---|---|
| `R3-03.01` | `finite_two_tier_basis` | Extend a shallow basis within the full finite carrier. |
| `R3-03.02` | `finite_two_tier_cost` | Bound the selected basis cost by shallow and remaining rank. |
| `R3-03.03` | `selected_uniform_row_depth` | Choose minimum natural row depth uniformly over places and twists. |
| `R3-03.04` | `selected_tested_row_local_matrix` | Construct a diagonal matrix with the exact sum-of-depths price. |
| `R3-03.05` | `selected_tested_row_index` | Combine tested prices with one level charge into actual IndexLe. |
| `R3-03.06` | `selected_tested_row_exact_short` | Consume the original literal strict cap to obtain ExactShort. |
| `R3-03.07` | `selected_two_tier_prefix` | Construct an actual prefix, retaining q, t, near rank and sharp norm. |
| `R3-03.08` | `selected_two_tier_exact_short` | Feed the actual two-tier bound into the strict exact-short receiver. |

The three source files are `TwoTierSelection.lean`, `SelectedTestedRowPrice.lean`, and `CostedSelection.lean` in the S34Plus research directory. Exact path, blob, SHA-256, size, source scope, fixture and expected declaration for each root are in the manifest and `PROPOSED_ROOTS.json`.

The generic two-tier proof does not require nonnegative costs or tau <= H; it only needs the two stated upper bounds. The arithmetic costs are nonnegative because they are natural depths times prime logarithms. The arithmetic receiver adds no sign premise on delta and no positive-dimension premise to the old exact-short type. The original near-spanning inequality remains relative to `D.rowDim`, not to an arbitrary chosen smaller space. The same q and t are retained explicitly, with all-embedding covolume bounds and the `2n log d` gain.

The independent original parameterized expectations were committed before their corresponding candidates:

| Original expectation module | Commit |
|---|---|
| `TwoTierExpected.lean` | `26394c227a22fda9f4a12ee70e70dc8044631836` |
| `TestedRowPriceExpected.lean` | `597632f53acd7da7b76d195491ae7e502369475b` |
| `CostedSelectionExpected.lean` | `5487518cfee27de4d5a71aea4455c7e3f23a81a3` |

The unchanged central comparator expects closed proposition constants. The three `Closed*Expected.lean` files mechanically move the original binders under `forall`. They were serialized after candidate authoring and are honestly labelled **post-body mechanical closed serializations**. The original pre-body bytes are preserved, as is their ancestry. Neither form imports the new candidate modules. Rigid equality of types, binders and universes remains unexecuted.

The small proposal serializer authenticates those bytes and reuses the existing R2 comparator and five control sources. It generated three fixtures, two consumers and five controls, but ran no Lean checks. It does not change or bypass the frozen 61-root R2 registry. Central must review and route the separate eight-root proposal.

## 4. Quantitative obstruction and strict/aggregate separation

For `R_p(k)=dim span{z in V : e_p(z)<=k}`, every independent n-row subset satisfies

\[
\sum_{z\in B}c(z)\ge
\sum_p\log p\sum_{k<h_p}(n-R_p(k))_+.
\]

This lower bound measures rank lost in the actual depth filters. It can be strict because per-prime cheapest families may be incompatible. The global weighted profile handles that coupling; independent per-prime choices do not.

For the served diagnostic d=9239, p=535919, the existing source obstruction concerns uniform full-row clearing: `C_D L^39 < n h_p log p`. Combining it with an affordable tested-row certificate shows that, when `k+1 >= theta h_p` and theta > 0,

\[
\frac{(n-R_p(k))_+}{n}<\frac{1}{\theta L^{39}}.
\]

This gives a necessary shallow-rank requirement for that rowwise scheme. The tested prime pair does not instantiate Data, determine any actual row, or measure R_p(k). The source lower bound for h_p must not be used as a lower bound for each minimal row depth. The exact diagnostic includes primality, the nonsplit residue, the collision margin, and `64^39=2^234`.

The sharp ordinary covolume can be kept as `V_sharp=n(H-mr+L-2 log d)`. For the **strict** selected-index receiver, the price cap remains exactly C_D. For a separate, same-family aggregate completion, the paper algebra gives `J_short=2 delta-2n log d`. The scalar aggregate expression can then use `delta_eff=delta-n log d`, allowing `delta<=C_D+n log d` only after that sharpened compatible completion and the other aggregate hypotheses are established. The actual `IndexLe` always carries delta. This aggregate refinement is a paper observation in `depth_cost/depth_cost_note.md`; no new aggregate adapter was implemented or qualified, and the strict cap was not enlarged.

## 5. Qualification: exact attempts and missing phases

Target compact epoch: Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Live runtime validation rehashed all 12,770 recorded members successfully. Existing cached dependency objects were not independently rebuilt.

| Phase | Observed result and exact limit |
|---|---|
| Existing R2 scope generation | Ten selected-scalar/selected-actual comparisons authenticated and serialized; no elaboration implied. |
| Existing source-control regressions | 28 tests in ordinary Python and 28 in optimized Python passed: 13 generator and 15 qualifier tests per mode. |
| Existing independent scalar fixture | `R2Expected.F010` killed with exit -9 after 131.544 seconds; empty log; candidate and consumer not reached. Exact resource cause unknown. |
| Existing actual scope | Not run after the prerequisite block; canonical authenticated compact preparation unavailable. |
| New generic independent fixture | `TwoTierExpected.lean` stopped after 0.164 seconds with missing `Mathlib/Data/Complex/Basic.olean`; no candidate elaborated. |
| New proposal source generation | Eight proposed comparisons serialized; no exact-type comparison executed. |
| Candidate stock, literal type/universe/binder, axiom audit | Not run. |
| Four-channel declaration closure, fresh kernel, repeat | Not run. |
| Independent dependency rebuild, alternate checker | Not performed / not run. |
| Admission, original-unit promotion | Not performed; zero promotions. |

The scalar direct attempt was not an accepted canonical `qualify.py stock` run: it did not have the full authenticated compact preparation/compatibility receipt. Its raw command and failure are retained. The generic attempt used an available cache at the correct Mathlib source pin and found a missing object; that is a dependency failure, not a rejected proposition. No negative control was counted as passing because of a timeout, missing import or killed process.

The 1,156-project-module static import census is source-overlap evidence only. No four-channel declaration graph, new proof object, fresh-repeat object comparison or alternate-kernel receipt was produced. Those files are explicitly absent rather than represented by placeholders claiming success. No full transitive exclusion or independent-supplier cut is certified.

Raw evidence paths: `qualification_audit/scalar-partial-a/`, `qualification_audit/runtime-authentication-preserved/`, `qualification_audit/test-*.log`, `selection_math/narrow_receipt.json`, `selection_math/logs/TwoTierExpected.log`, and `new_root_probes/`.

## 6. Finite controls and their meaning

Exact finite controls passed **447,924 explicit property checks per mode**, across 163 small integer row pools, in ordinary and optimized Python. The mathematical reports agree. Rational Gaussian elimination was cross-checked against independent integer-minor enumeration; exhaustive independent-subset search supplied the minimum-cost oracle. Tests use explicit exceptions, so Python optimization cannot remove the gates.

The cases include empty and zero-rank pools, zero or infeasible target sizes, ties, signed generic weights, repeated tagged vectors, two-tier bounds with tau > H, and logarithmic costs represented exactly by integer products. There were 22,536 integer-weight target cases, 11,213 logarithmic-price cases, 5,721 two-tier cardinality cases and 34,326 two-tier bound cases per mode.

Four finite crossed-prime examples show why independent prime choices fail. For example, two independent rows have depths at 2 equal to (0,5) and at 3 equal to (5,0). Selecting one row, each separate prime minimum is zero, but no row attains both. The minimum common-row product is 32, not 1. This is a generic finite example, not an arithmetic counterexample.

The unchanged baseline `finite_controls.js` also passed its original 59 checks (48 positive scalar, five negative and six arithmetic-fixture checks). These controls corroborate the finite reductions and numerical diagnostic. They do not prove the general theorem, supply an actual arithmetic certificate, or replace Lean qualification. The complete scripts, commands, outputs and identities are in `finite_validation/`.

## 7. Round 2 comparisons: donor evidence and new disposition

| ID | Root | Historical donor disposition | This execution |
|---|---|---|
| `R2-03.01` | `selected_near_half` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |
| `R2-03.02` | `selected_served_diagonal_cannot_meet_cap` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |
| `R2-03.03` | `selected_served_diagonal_gap` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |
| `R2-03.04` | `selected_clearance_scalar_gap` | `STOCK_COMPILED_EXACT_CONSUMER_TIMEOUT` | `BLOCKED_ENVIRONMENT_BEFORE_CANDIDATE` |
| `R2-03.05` | `selected_diagonal_determinant_norm` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |
| `R2-03.06` | `selected_diagonal_index` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |
| `R2-03.07` | `selected_diagonal_level_price_nonneg` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |
| `R2-03.08` | `selected_diagonal_local_matrix` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |
| `R2-03.09` | `selected_diagonal_prime_price_le_total` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |
| `R2-03.10` | `selected_diagonal_prime_price_nonneg` | `CANDIDATE_UNCOMPILED` | `NOT_RUN_PREREQUISITES_BLOCKED` |

The independent `R2SelectedDiagonalExpected.lean` was used for the diagonal comparison packet. The historical candidate-importing `SelectedDiagonalPriceExpected.lean` was not substituted as an independent fixture. Donor evidence is preserved separately and is not transferred by ancestry to either the assigned or later PR head.

## 8. All seventeen original units

| Original unit | R3 disposition | Remaining boundary |
|---|---|---|
| `S34P.01` | `GENERIC_SUPPORT_SOURCE_RETAINED_NO_NEW_QUALIFICATION` | Generic nonempty-independent-family dimension implication remains a support result. It does not construct an actual family or prove arithmetic row positivity. No fresh qualification of this original unit was completed in R3. |
| `S34P.02::aggregate-2L` | `GENERIC_SUPPORT_SOURCE_RETAINED_NO_NEW_QUALIFICATION` | The original 2L scalar paired-covolume cancellation source remains unchanged. Its two inequalities must still come from one compatible arithmetic witness. R3 adds no qualification or supplier discharge. |
| `S34P.02::old-long-3L` | `GENERIC_SUPPORT_SOURCE_RETAINED_NO_NEW_QUALIFICATION` | The original 3L scalar cancellation source remains unchanged and is distinct from the 2L aggregate route. No actual short or old-long supplier is manufactured by this algebraic support lemma. |
| `S34P.03` | `HYBRID_RECEIPT_SOURCE_PRESENT_INDEPENDENT_JOIN_UNDISCHARGED` | joint_covolume_receipt_exact has an actual source body, but it projects shared_targets_via_m48_hybrid and retains attributed marked/level index input. The separate selected-prefix completion supplies a common-witness quotient and paired lower bound only after its actual IndexLe is supplied. Independent same-family affordability and full qualification remain open. |
| `S34P.04` | `OPEN_ACTUAL_SELECTED_INDEX_AFFORDABILITY` | The strict independent short-family supplier is not discharged. Existing normalization and selected-index receivers preserve the exact short statement; short_family_covolume_via_hybrid remains attributed. New tested-depth and two-tier candidates reduce cost to actual common-pool depth/rank data but retain explicit cost/coverage hypotheses. No delta-sign or positive-dimension premise is added to the original target. |
| `S34P.05::exact-long` | `EXACT_LONG_CANDIDATE_PRESENT_UNQUALIFIED` | An exact-long candidate exists: long_forms_independent consumes long_forms_five_halves_via_trace. Its source explicitly handles the empty-row case and retains arbitrary original prefix/index/covolume binders. It is not replaced by a positive-dimension variant. Literal-type, compiler and transitive excluded-dependency qualification remain outstanding; no new result on this original unit is claimed. |
| `S34P.05::selected-quotient` | `HYBRID_QUOTIENT_SOURCE_AND_CONDITIONAL_SELECTED_JOIN_UNQUALIFIED` | The existing selected-quotient body projects the hybrid exact receipt. The selected-prefix common completion separately has actual quotient and paired-lower sources on the given witness, conditional on its IndexLe and retained row-positivity input. This is a different contract from exact old long. Independent affordability and full source qualification are not established. |
| `S34P.06` | `OPEN_INDEPENDENT_ACTUAL_AGGREGATE_SUPPLY` | joint_aggregate_supply has a hybrid-derived body. The separate joint_aggregate_supply_of_selected_index and selected_prefix_aggregate_budget sources give the full aggregate receipt conditionally from M48SelectedIndexSupply, on the same prefix and completion. Neither the new finite selection lemmas nor the tested-depth diagonal prove the required arithmetic affordability. The aggregate target remains distinct from strict exact-short scope. |
| `S34P.07` | `GENERIC_CONDITIONAL_SUPPORT_RETAINED_NO_NEW_QUALIFICATION` | The scalar star deduction remains conditional on positive n and both actual budget inequalities. It supplies neither positivity nor an affordable selected receipt. No new qualification of the original mapped root is asserted. |
| `S34P.08::exact` | `CONDITIONAL_EXACT_UPPER_SOURCE_INDEPENDENT_SUPPLIER_BLOCKED` | prime_error_via_joint_covolume_of_short factors the upper through an explicit exact-short supplier, existing exact-long candidate, row positivity and retained selector/rebase inputs. The hybrid instance is separate. The independent short supplier and full dependency/qualification chain remain unestablished; the original strict/coarse scope is unchanged. |
| `S34P.08::aggregate` | `HYBRID_AGGREGATE_UPPER_SOURCE_INDEPENDENT_ROUTE_BLOCKED` | The named aggregate upper source exists and uses joint_aggregate_supply, whose present body is hybrid-derived. Conditional selected-index aggregate support does not discharge its independent arithmetic input. No terminal or eventual prime-error qualification is transferred from a support or finite-control result. |
| `S34P.09` | `ENGINEERING_GATE_NOT_COMPLETED_NO_THEOREM_COUNT` | The matched-epoch replacement dependency/cost receipt has not been completed. R3 source identities, finite controls and blocked execution logs do not substitute for the required actual roots, four edge kinds, new costs and retained D/O/R. This unit is engineering evidence and contributes no Lean theorem or proof count. |
| `I333.S34PLUS.EXACT.C` | `CONDITIONAL_CLOSURE_SOURCE_RETAINED_NO_NEW_QUALIFICATION` | The mapped ExactCovolumeSupplier-to-RH conditional source remains unchanged. It does not instantiate the required independent exact-short, exact-long and positive-row inputs. No unconditional RH or original-unit promotion follows. |
| `I333.S34PLUS.AGG.C` | `CONDITIONAL_FULL_AGGREGATE_CLOSURE_RETAINED_NO_NEW_QUALIFICATION` | Effective routing is to rh_of_aggregate_covolume_supplier_full in FullClosure.lean, with literal FullDefect.S34PC expectation; the frozen planned root is retained separately. The source converts FullAggregateSupplier to the aggregate closure. Its supplier premise remains open and no fresh original-root qualification is claimed. |
| `I333.S34PLUS.T::exact` | `CONDITIONAL_AND_HYBRID_TERMINALS_PRESENT_INDEPENDENT_TERMINAL_BLOCKED` | The source exposes conditional normalization/selected-index terminals and an explicitly named hybrid instance. These are not an admitted independent instantiation of the frozen exact terminal. Actual affordability and all exact-source qualifications remain outstanding; RH stays open. |
| `I333.S34PLUS.T::aggregate` | `HYBRID_AGGREGATE_TERMINAL_PRESENT_INDEPENDENT_TERMINAL_BLOCKED` | The named aggregate terminal has a source body through the existing hybrid-derived aggregate upper. It is neither independent supplier admission nor a qualified global RH proof. The conditional selected-index aggregate route remains a source receiver only until its arithmetic premise is proved and all gates complete. |
| `I333.S34PLUS.ROWPOS` | `ACTUAL_INDEPENDENT_ROUTE_SOURCE_PRESENT_UNQUALIFIED` | data_rowdim_pos_for_exact_covolume has an actual body through Data.m47_actual_positive_row_candidate; the latter derives positivity from actual M47 row-rank and positive column dimension. The missing effective registry mapping is not missing source. This intended independent route has no fresh exact-type/stock/closure/alternate qualification here, so neither the original unit nor transitive independence is promoted. |

The full frozen contract rows, effective routes, source identities and source-reference explanations are retained in `qualification_audit/ORIGINAL_17_DISPOSITIONS.json` and its Markdown companion. In particular, absence of an effective mapping is not absence of source. The actual arbitrary-prefix exact-long and M47 row-positivity candidates remain present and unqualified. The full aggregate conditional route remains distinct from the historical planned root. S34P.09 remains an engineering gate, never a theorem count.

## 9. Receiving interfaces and smallest remaining work

**Arithmetic task:** for one common original short pool and one q,t per admissible D, establish a quantitative lower bound on the rank of the rows whose combined, uniformly tested exceptional-prime cost is small enough. Prove the rank-profile affordability inequality in Section 2, or its full-span two-tier sufficient condition. This is the smaller unresolved depth-distribution statement. Existence of some clearing exponent, total unfiltered rank, or the already known uniform diagonal obstruction does not establish it.

**R3-02 handoff:** supply actual source/physical depth tests with a justified uniform bound before all places and twists. The present R2 source depth is chosen after the place. It cannot be reused as a global row price without a uniformization argument. The new least-uniform-depth existence result uses only the existing unmarked clearance; it proves no distribution estimate.

**R3-04/05 handoff:** consume the one selected family through `m48_selected_index_of_exceptional_places` and `m48_exact_short_of_selected_index`, retaining the original cap, q, t, actual rows, all-embedding bound, and one level charge. The selected-prefix completion, quotient and paired aggregate budget must use that same family. Exact-long and positive-row sources retain their separate literal-type and dependency obligations. The universal S4 supplier remains a stronger, separate scope.

**First formal task:** restore an authenticated compact source/runtime stage, complete the independent `R2Expected.F010` fixture, then the unchanged scalar candidate and `R2Probe.CheckSelectedScalar`; finish canonical scope qualification and a separate repeat before selected-actual. For the new generic source, restore the pinned missing dependency and qualify the independent fixture before its candidate and exact consumer. Central must route the proposed eight-root map. Do not retry the same empty-log kill without correcting a concrete execution condition.

## 10. Artifacts, reproducibility and attribution

The delivery contains the required handback, full-index patch, manifest and evidence ZIP, plus a verified-upload receipt. The evidence includes a prerequisite Git bundle preserving fixture ancestry; all twelve source/fixture/proposal postimages; unchanged original comparison fixtures and consumers; new comparison source; raw source-control and finite-test logs; exact failures; runtime/member identities; source/patch replay receipts; and complete member checksums. No new .olean, declaration-closure, repeat or alternate-checker artifact exists.

To inspect history from a checkout containing the assigned base, use `git bundle verify R3_S34plus_source_history.bundle` and fetch the isolated branch from that bundle into a separate review ref. Alternatively apply `R3_S34plus_2026-12-10.patch` on exactly the assigned base. Its expected post-tree is recorded above. The package builder performed the clean-index replay already; applying at another head creates a separate source requiring separate qualification.

The evidence index excludes only itself from its own member-hash list to avoid self-reference. The delivery receipt contains final outer-file hashes, verified Drive parents, byte counts and provider checksums for the research artifacts. The receipt excludes its own identity from that list; its upload metadata is verified separately.

All source references bind to `HMarcusWH/zeta-23-lean@9f62bf89b4e86adcdfea155c2322859bed000bdd` unless explicitly identified as the new isolated source. Existing arithmetic, norm, level and clearance inputs retain **Alpöge / Claude / Anthropic** attribution, upstream **`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`**, Apache-2.0. Permitted axioms remain `propext`, `Classical.choice`, and `Quot.sound`. No new axiom, sorry, admitted proof, hidden RH premise or replacement supplier has been introduced or accepted.

---

## Appendix A — complete paper derivation

**Source examined:** `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
**Disposition:** new paper derivation and proposed Lean support source; the actual arithmetic depth-rank estimate and the independent selected-index supplier remain open. No result here is a lower bound for the optimal matrix index.

### A.1. The source interface permits this selection

The literal `M48SelectedPrefix` in `Continuation/M48SelectedPrefix.lean` requires one positive rational `q` realizing the hybrid valuations, a finite translate set `t` satisfying its count cap, independent rows, the original near-spanning inequality, membership in the actual scaled projected image of integral ramified columns, and the ordinary covolume bound. It does **not** require the selected rows to span the entire original union of projected ranges. That distinction permits rank-truncated selection while preserving the original contract.

Fix one datum `D : Data P`. Take the same `q`, translate set `t`, and short column set `S` used in `m48_selected_prefix_sharp`. Thus

\[
|t|\dim_\mathbb C(\mathrm{Column})\le 5\,\mathrm{rowDim}\log(1+b^2),
\qquad
\dim_\mathbb C\sum_{s\in t}\operatorname{range}(\mathrm{projectedPoincare}_s)
\ge (1-4/b^2)\mathrm{rowDim}.
\]

Every `φ ∈ S` is in `D.integralRamified`, and `hybrid_short_norm` supplies, for every translate `s` and every ordinary embedding `σ`,

\[
\left\|\Theta_1(q\,\mathrm{projectedPoincare}_s\phi)\right\|_\sigma^2
\le \exp(H-mr+L\,\mathrm{budget}-2\log d).
\]

Choose a single finite column basis `a ⊂ S` before any local place or twist. The actual finite candidate set is

\[
\mathcal V=\{z_{s,j}=\mathrm{m48ScaledMap}(D,q,s,a_j):s\in t,\ j\in\mathrm{Fin}(\dim\mathrm{ramifiedColumns})\}.
\]

Repeated equal row values are identified in this finite set. This loses no independent family. The proof of `m48_span_translates` shows that its span is precisely the original sum of projected ranges. Write `R=dim span(𝒱)` and

\[
n_0=\left\lceil(1-4/b^2)\mathrm{rowDim}\right\rceil_{\mathbb N}.
\]

Then `n₀ ≤ R`. If `n₀=0`, the empty family is covered without any positive-dimension assumption. These source facts retain their stated Alpöge / Claude / Anthropic attribution and their existing qualification obligations; this paper derivation does not establish a transitive dependency cut for them.

### A.2. A place-independent weight on each actual candidate row

Let

\[
\mathcal E' = \mathrm{m48ExceptionalPlaces}(D)\setminus\{N\},
\qquad h_p=\mathrm{m48ProjectedClearance}(D,p).
\]

For `p ∈ 𝔈′` and `z ∈ 𝒱`, define `e_p(z)` to be the least natural integer `e` such that

\[
\forall\iota:\mathrm{PadicPlace}(p),\ \forall\vartheta:\mathrm{MFoldTwist}(D),
\quad p\perp\mathrm{levelNorm}(\vartheta)
\Longrightarrow \Theta_\vartheta(p^e z)\in\mathrm{integralForms}(\iota).
\]

The actual theorem `m48_clear_projected_row` supplies the witness `h_p`, so this least integer exists and satisfies `0≤e_p(z)≤h_p`. The minimum is over natural prime powers for one row, uniformly over all places and twists. It is not the minimum determinant price for a family.

This definition resolves an essential quantifier issue. The R2 theorem `m48_marked_physical_depth` chooses a source depth after the place `ι` but before the twist. Such a depth cannot simply be used as a pre-place global price. Any source estimate used below must bound `e_p(z)` uniformly in `ι`, or prove the displayed all-place assertion directly. Per-place bounds `e≤jetCeil p` can be raised to the common `jetCeil p` by closure of the integral lattice under multiplication by `p`; consequently the least uniform depth is also at most `jetCeil p`. That optional bound still gives no depth-distribution estimate.

Define the single global row weight

\[
c(z)=\sum_{p\in\mathcal E'}e_p(z)\log p\ge0,
\qquad H_{\max}=\sum_{p\in\mathcal E'}h_p\log p.
\]

All choices of `q,t,a,e,c` precede the selected row family, the local place, and the multifold twist. In particular, selection is performed once using the combined weight, not separately at each prime.

For an independent subset `B⊂𝒱` of cardinality `n`, enumerate its rows as `y : Fin n → D.rows`. At a non-level exceptional prime, the diagonal matrix with entries `p^{e_p(y_i)}` clears those same rows at every permitted place and twist. Its determinant norm is exactly

\[
\exp\!\left(-\log p\sum_i e_p(y_i)\right).
\]

Hence its total non-level price is exactly `Σ_{z∈B}c(z)`. Retain the original translate set `t` in the selected-prefix record and charge

\[
L_N(t)=|t|\dim_\mathbb C(\mathrm{Column})\,\mathrm{allowedLoss}(N)\log N
\]

once, by `m48_level_projected_index`. One may prune unused translates to reduce this charge, but the theorem below does not need or claim an optimum for that additional discrete optimization. Every nonexceptional prime uses the existing identity-clearing branch on the same `q,t,y`.

For each chosen row, the sharp ordinary norm bound above is inherited unchanged. `covolumeSq_le` therefore gives

\[
\mathrm{covolumeSq}(\Theta_1\circ y,\sigma)
\le\exp\!\left(n(H-mr+L\,\mathrm{budget}-2\log d)\right).
\]

The `2n log d` gain is retained. No arbitrary low-cost rows outside the original short carrier have been substituted.

### A.3. Exact finite rank-profile theorem

For `0≤n≤R`, let `0=λ₀<λ₁<⋯<λ_m` be the distinct positive values of `c` on `𝒱`, together with zero, and let

\[
\mathcal V_j=\{z\in\mathcal V:c(z)\le\lambda_j\},
\qquad R_j=\dim_\mathbb C\operatorname{span}(\mathcal V_j).
\]

If all weights vanish, take `m=0`; the displayed empty sum is zero. Then

\[
\boxed{\quad
\min_{\substack{B\subseteq\mathcal V\ \mathrm{independent}\\|B|=n}}
\sum_{z\in B}c(z)
=\sum_{j=0}^{m-1}(\lambda_{j+1}-\lambda_j)\,(n-R_j)_+.
\quad}
\]

Here `(n-R_j)₊=n−min(n,R_j)` is an integer rank deficit. Equivalently, the finite sum is the integral of `(n−dim span{c≤u})₊` over `u≥0`; the finite sum is the primary exact statement, requiring no analytic integration theorem.

#### Proof without an assumed exchange theorem

Start with the empty set and process the nested sets `𝒱₀,…,𝒱_m`. At stage `j`, extend the previously selected independent subset inside `𝒱_j` until its cardinality is `min(n,R_j)`. Each extension step is justified as follows: if the current size is below `min(n,R_j)`, its span has smaller dimension than `span(𝒱_j)`. Consequently some actual vector of `𝒱_j` lies outside its span. Adding that vector preserves linear independence. Finiteness terminates the extension. The final set has `n` rows because `R_m=R≥n`.

At the end of stage `j`, either `n` rows have already been selected or the selected rows span all of `𝒱_j`. In the latter case no later independent extension can add a vector belonging to `𝒱_j`. The final set therefore contains exactly `min(n,R_j)` rows of cost at most `λ_j` simultaneously for every threshold. Its number of rows of cost greater than `λ_j` is exactly `(n-R_j)₊`.

For any other independent `n`-row set `B`, its rows in `𝒱_j` are independent inside a space of dimension `R_j`; thus at least `(n-R_j)₊` of its rows cost more than `λ_j`. The elementary finite layer identity is

\[
\sum_{z\in B}c(z)
=\sum_{j=0}^{m-1}(\lambda_{j+1}-\lambda_j)
\,|\{z\in B:c(z)>\lambda_j\}|.
\]

It follows by writing each weight as the sum of the consecutive gaps below it and swapping two finite sums. Every gap is nonnegative, so the rank deficits lower-bound every independent set's cost. The constructed nested selection attains all those lower bounds at once. This proves the formula.

### A.4. An actual sufficient criterion for the strict selected-index receiver

Put `C_D=5 rowDim log(1+b²) budget`. With the actual choices in Sections 1–2, the following condition suffices:

\[
\boxed{\quad
L_N(t)+\sum_{j=0}^{m-1}(\lambda_{j+1}-\lambda_j)(n_0-R_j)_+
\le C_D.
\quad}
\]

The theorem constructs one independent `n₀`-row family inside the actual short carrier. Its rank meets the original near-spanning threshold, its ordinary covolume retains the sharp gain, and its diagonal local prices work uniformly at all places and twists. The existing `m48_selected_index_of_exceptional_places` then gives `D.IndexLe y δ` with the displayed total `δ≤C_D`. `m48_exact_short_of_selected_index` consumes that exact family. No positive dimension or sign premise is added to the old exact-short type.

This reduction has discharged the simultaneous-selection problem, the norm compatibility, the finite matrix construction, the logarithmic conversion, and the level/identity bookkeeping. What remains is an estimate on the ranks of explicitly defined subfamilies of the actual short candidate rows. That is a depth-distribution obligation, not the original `IndexLe` statement renamed as a hypothesis.

Within this fixed finite candidate carrier and this rowwise diagonal scheme with fixed level charge, the rank-profile condition is necessary as well as sufficient. It is only sufficient for the unrestricted selected-index target: non-diagonal quotient pivots, place-specific cancellations, a different short column basis, or a smaller used translate set can be cheaper. No optimal matrix-index conclusion follows from failure of this condition.

### A.5. Two-tier finite bound and its proposed Lean formalization

If `0≤τ≤H`, every candidate has weight at most `H`, and the shallow set `F={z∈𝒱:c(z)≤τ}` has rank `r`, then the same construction gives

\[
\min_{|B|=n}\sum_{z\in B}c(z)
\le \min(n,r)\tau+(n-\min(n,r))H.
\]

For the full original rank `n=R`, this is `rτ+(R−r)H`. It quantifies exactly how much coverage is retained cheaply and how much is completed at the expensive rate. A sufficient full-rank affordability test is therefore

\[
L_N(t)+r\tau+(R-r)H\le C_D.
\]

The proposed Mathlib-only roots `finite_two_tier_basis` and `finite_two_tier_cost` formalize the full-rank statement. They extract a basis of `F`, extend it inside `𝒱`, prove the intersection with `F` still has rank `r`, and split the actual finite cost sum. Their independent literal expectations were frozen in commit `26394c227a22fda9f4a12ee70e70dc8044631836` before the candidate. Their compilation attempt stopped while importing the fixture because the pinned cache lacked `Mathlib/Data/Complex/Basic.olean`; neither candidate was elaborated. The complete multi-threshold optimum above is a paper proof, not a compiled Lean theorem.

### A.6. Necessary actual depth-rank tails and the served-prime diagnostic

For a prime `p`, define

\[
R_p(k)=\dim\operatorname{span}\{z\in\mathcal V:e_p(z)\le k\}.
\]

Every independent `n`-row set must contain at least `(n−R_p(k))₊` rows of depth greater than `k`. Thus its rowwise diagonal price satisfies the new distribution-sensitive lower bound

\[
\sum_{z\in B}c(z)
\ge\sum_{p\in\mathcal E'}\log p\sum_{k=0}^{h_p-1}(n-R_p(k))_+.
\]

This follows from the integer identity `e=Σ_{k<h_p}1_{k<e}` and finite sum interchange. The right side need not be attainable: minimizing separately at different primes may choose incompatible rows. The global weighted rank profile in Section 3 resolves that incompatibility exactly for the diagonal scheme.

In particular, at `d=9239`, `p=535919`, the already integrated theorem gives, for positive row dimension and every admissible selected prefix,

\[
C_D L^{39}<n h_p\log p.
\]

Suppose a rowwise depth certificate is affordable. For any `k<h_p`, its low-depth candidate rank must obey

\[
(n-R_p(k))_+(k+1)\log p\le C_D-L_N(t)\le C_D.
\]

If `k+1≥θh_p` for `θ>0`, combining these inequalities yields

\[
\boxed{\quad
\frac{(n-R_p(k))_+}{n}<\frac{1}{\theta L^{39}}.
\quad}
\]

Equivalently, an actual shallow-rank deficit of fraction `ε` at depth fraction `θ` is incompatible with an affordable rowwise certificate whenever `εθ≥L^{-39}`. This is a quantitative requirement on an actual depth distribution. It does not assert that the required rank deficit is present. No values of `R_p(k)` have been computed or proved here; the pair `d,p` alone does not determine `D` or the short row carrier.

At the source lower bound `L≥64`, `L^39≥2^234`. That large scale explains why removing a modest number of full-price rows is insufficient; an actual low-depth spanning estimate must account for almost all required directions at a sufficiently low depth. The strict selected threshold itself may leave no spare rank: the inherited full candidate rank is only known to be at least `n₀`. Filtering even one independent direction therefore requires an explicit rank estimate and cannot be justified by the original near-spanning receipt alone.

### A.7. Exact remaining arithmetic task and receiving interfaces

For one common choice of `q,t,a` per admissible `D`, prove either the weighted rank-profile inequality in Section 4, or the two-tier bound in Section 5 with actual `τ,H,r`. The most direct smaller input is a uniform all-place source/physical depth test on a subset of the original short generators together with a lower bound on the span of their actual projected images. The R3-02 bridge may provide the local tests; its per-place depth bound must be converted to the required uniform statement or a separately justified pre-place aggregate price.

No such quantitative depth-rank estimate has been supplied here. Consequently `M48SelectedIndexSupply`, the strict exact-short supplier, `S34P.03`, selected-quotient compatibility, the paired aggregate budget, exact-long/row-positivity inputs, and all RH terminals retain their previous dispositions. Universal S4 is a separate stronger scope. The next join is the named existing selected-index/served-place receiver on the one constructed family; it must not be bypassed with arbitrary scalar witnesses.

