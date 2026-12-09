# S34+ handoff: selected-family local index and joint covolume

9 December 2026. **Strict supplier status: OPEN.** This handoff delivers an isolated source patch, mathematical deductions, reproducible finite controls and a complete 17-unit source disposition. It does not promote any original contract, close RH, or certify an arithmetic supplier.

## 1. Source identity and review boundary

| Identity | Value |
|---|---|
| Baseline PR #333 head | `35de178dbbca5700ec884f368ec7849075a296fe` |
| Baseline tree | `d5de256b4896caeb40e51479943992fd6701e4c7` |
| Latest PR head observed at handoff | `95a2823664d175d2fb302787270ab95ae48693bc` |
| Latest PR tree observed at handoff | `6ef4afb4fc4073c5ee31326fadca0e8bc3338c2c` |
| Arithmetic parent | `21d8cd42b40cfd8dfb4e290b28860cb4615c7ca8` |
| Main observed at intake | `f6471f0e2027e2aaaca1315e0768826ee01e5840` |
| Isolated review branch | `research/s34plus-quotient-pivots-35de178d-20261209` |
| Independent fixture commit | `a4c1545ba74b2cff17713f489e275a6d8174ea4e` |
| Initial candidate/evidence commit | `5a939d94c781b7f6a52ac5c4696ce0c640f75e03` |
| Initial candidate tree | `a5226f6e5af0bfe1d11a7a7e3bffef3e7ac20b9c` |
| Frozen contracts blob | `35e3a76164f898cb8fac8183827d52e953d46e92` |
| Implementation map blob | `e3bdf133614e21017687dc3ea789dee40137ab09` |

The baseline was refreshed before edits and again after the candidate commit. The final readback observed PR #333 advancing concurrently to `95a2823664d175d2fb302787270ab95ae48693bc`; it remained draft/open/unmerged. The six changed paths comprise one analytic source adjustment plus publication workflow/policy/seal updates, with no overlap against this review patch. [concurrent-pr-update.json](evidence/concurrent-pr-update.json) records the exact comparison. This patch and its proof-status evidence remain based on `35de178d`; no result is transferred to the newer PR head. No write targeted PR #333's branch, main, an arithmetic owner branch, a frozen contract, an existing expected fixture, a source seal or a manual claim flag. `RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` remain unchanged.

The selected-index expected fixture was committed independently before this patch. It was transcribed from the literal assignment **after the existing terminal already existed**; it is not represented as a historical pre-candidate freeze. Original frozen fixtures are untouched. The initial [source manifest](source-manifest.json) records exact blobs for all 22 source/evidence files at the candidate commit. The subsequent qualification evidence is bound to this same candidate commit; no proof-source correction resulted from that attempt.

## 2. What the patch adds

### Generic local matrix construction

[ValuationQuotientPivots.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/5a939d94c781b7f6a52ac5c4696ce0c640f75e03/Zeta23/Step4Compression/Common/ValuationQuotientPivots.lean) contains actual proof bodies for:

- `Zeta23.Step4Compression.Common.exists_irredundant_span_modulo`
- `Zeta23.Step4Compression.Common.independent_of_irredundant_span_modulo`
- `Zeta23.Step4Compression.Common.exists_irredundant_quotient_pivot_matrix`

**Compiler status: all three generic proof bodies remain uncompiled; prerequisite setup was blocked before they could be checked.**

The first theorem deletes generators redundant modulo an integral submodule $N$, retaining a finite subfamily $t$ that generates the original rows modulo $N$. The second uses maximal valuation among the nonzero coefficients of a hypothetical field-linear relation: division by that coefficient puts every ratio in the valuation ring, contradicting irredundancy modulo $N$. The third applies the existing block-triangular clearing construction. Given one clearing factor $b_j$ for each retained row, it produces a matrix on **the entire original list**, with determinant $\prod_j b_j$ and every recombined row in $N$. Empty lists, repeated rows and integral rows are included.

This can remove more charged rows than ordinary field-linear dependence can. Over $\mathbf Z_{(3)}$, with $N=\mathbf Z_{(3)}^2$, the independent vectors $y_1=(1/3,0)$, $y_2=(1/3,1)$ satisfy $y_2-y_1\in N$. The matrix

$$
A=\begin{pmatrix}3&0\\-1&1\end{pmatrix}
$$

clears both rows with determinant 3, compared with determinant 9 for clearing each row separately.

These are local matrices permitted by `IndexLe`. They do not replace the globally selected `w.y` in the ordinary covolume estimate. Local pivot choices may depend on the prime, place and multifold twist; the selected family, its rational scale and the common price function must precede those choices.

The construction is not an optimal elementary-divisor algorithm. For rows $(1/9,1/3)$ and $(1/9,0)$, an original-row pivot subset can still charge exponent 4, while a transformed generating basis achieves exponent 3. The existing tested-generator receiver can accommodate such transformed generators, but a bound for the actual arithmetic projected rows is still needed.

### Shared M48 delta proposed for owner review

The source audit confirmed that `Data.Θ` takes `D.MFoldTwist`. The current M48 source still had 13 `D.Twist` binders in declarations that pass that argument to `Θ`:

| Shared file | Binders repaired | Baseline blob | Proposed initial blob |
|---|---:|---|---|
| `M48UnmarkedScale.lean` | 4 | `abd20189002c3b559241f2182ebe95c88bd6781a` | `03f9ed9e9c4378e15ede578d48e63e27e1dfd6ed` |
| `M48HybridNormalization.lean` | 2 | `0ba04d32c91e4785f9b25f5ce455e33bab99c4d2` | `bc4963b9fe216d19e2a28727976badec0c519231` |
| `M48ServedClearance.lean` | 7 | `26f37d19ab4c1883520cc4915aa3e34b810c4321` | `78facbdda72c0ac3867b234a011e15e8290c5232` |

The proposed interfaces retain every permitted multifold twist, every place, and `p.Coprime ϑ.levelNorm`. Lower tame/good-datum uses follow the existing downward multifold-to-twist transport. No identity-twist restriction or conversion from an arbitrary ordinary twist into a multifold twist was introduced.

The served-clearance patch also changes `m48_projected_family_pivots` to use the quotient-aware pivot theorem and adds the source-level negative control
`Zeta23Arithmetic.Research.Step4Compression.Continuation.m48_served_uniform_logprice_over_selected_budget`.
It extends the existing coarse exponent comparison to include $\log p$. It is a comparison of coarse construction prices, **not an optimal-index lower bound**. The baseline historical error and new patch's qualification status are separated in section 7.

### Same-family completion and aggregate candidates

Three additive files contain eight new roots, all still uncompiled and all under `Zeta23Arithmetic.Research.Step4Compression.S34Plus`:

| File | New roots |
|---|---|
| [SelectedPrefixCompletion.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/5a939d94c781b7f6a52ac5c4696ce0c640f75e03/Zeta23Arithmetic/Research/Step4Compression/S34Plus/SelectedPrefixCompletion.lean) | `fixed_completion_quotient_of_row_pos`, `fixed_completion_paired_lower_of_row_pos`, `selected_prefix_length_pos`, `selected_prefix_common_completion` |
| [SelectedPrefixBudget.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/5a939d94c781b7f6a52ac5c4696ce0c640f75e03/Zeta23Arithmetic/Research/Step4Compression/S34Plus/SelectedPrefixBudget.lean) | `selected_near_aggregate_budget` |
| [SelectedPrefixAggregate.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/5a939d94c781b7f6a52ac5c4696ce0c640f75e03/Zeta23Arithmetic/Research/Step4Compression/S34Plus/SelectedPrefixAggregate.lean) | `selected_log_charge_le`, `selected_prefix_aggregate_budget`, `joint_aggregate_supply_of_selected_index` |

The common-completion statement first chooses **one** period function for the datum and then quantifies over every selected prefix and its actual `IndexLe` receipt. The quotient receipt, fitted twists, paired lower bound and complement price use the same fixed completion. The arbitrary-completion adapters allow an empty prefix; positivity of an actual selected prefix follows separately from the original near-spanning inequality and actual M47 row positivity.

The final adapter has the literal type
```lean
Zeta23Arithmetic.Research.Step4Compression.S34Plus.joint_aggregate_supply_of_selected_index
  (hs : Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedIndexSupply) :
  Zeta23Arithmetic.Research.Step4Compression.S34Plus.FullAggregateSupplier
```
It does not prove `hs`, supply universal M48 normalization, or replace the original frozen S34P.06 root.

## 3. Aggregate calculation

Let $d=\mathrm{rowDim}$, $n+k=d$, $\ell=\mathrm{logB}$, $B=\mathrm{budget}$, and $L=\ell B$. The actual source bounds used are

$$
b\ge1000,\quad \ell\ge64,\quad b\le L,\quad
kb^2\le4d,\quad |H|\le b^3,\quad
C=Q+kg\le kb^3/8.
$$

The bound on $H$ is the existing `m49_raw_main_height_abs`, with explicitly retained attributed M25 input. Its source elaboration and transitive closure are not certified by the scalar argument.

The original cap gives

$$
\delta\le5d\log(1+b^2)B\le15dL.
$$

No extra $\delta\ge0$ assumption is used. The elementary scalar theorem needs only $b\ge4$, so its boundary controls are stronger than testing the arithmetic lower bound alone.

From $kb^2\le4d$ and $b\ge4$, obtain $k\le d/4$ and $n\ge3d/4$. Also

$$
C-kH\le\tfrac98kb^3\le\tfrac92dL.
$$

Therefore the exact aggregate charge, with $J=2\delta$ counted once, satisfies

$$
J_*=(2d+n)L+2\delta+C-kH
 \le 3dL+30dL+\tfrac92dL=\tfrac{75}{2}dL.
$$

The target satisfies

$$
n\ell^2B=n\ell L\ge48dL.
$$

This proves the stated scalar consequence with slack. It uses the original quadratic near-spanning defect, without strengthening the selected-prefix structure to a quartic defect and without selecting a second family.

The aggregate implication is useful because a future proof of the original selected-index supply can feed both strict exact-short and literal aggregate interfaces. It supplies no new local determinant-price bound.

## 4. First remaining mathematical lemma

The unresolved task is an **affordable actual served-prime matrix supply on one selected prefix**. A sufficient source-shaped statement is the following proposition; it is recorded here as an obligation, with no declaration, axiom or placeholder proof added to Lean:

```lean
∀ (P : Parameters) (D : Data P),
  ∃ (w : M48SelectedPrefix D) (price : ℕ → ℝ),
    (∀ p ∈ (m48ExceptionalPlaces D).erase D.N, 0 ≤ price p) ∧
    (w.t.card * Module.finrank ℂ D.Column *
        (D.allowedLoss D.N * Real.log D.N) +
      ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, price p
      ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget) ∧
    M48ExceptionalMatricesOn D w
      ((m48ExceptionalPlaces D).erase D.N) price
```

Here `M48ExceptionalMatricesOn` quantifies over every served exceptional prime $p\ne N$, every $\iota:\mathrm{PadicPlace}\ p$, and every permitted $\vartheta:D.\mathrm{MFoldTwist}$ coprime at $p$. It requires an actual square matrix on all $\mathrm{Fin}\ w.n$ rows with

$$
e^{-\mathrm{price}(p)}\le \|\iota_p(\det A)\|,
\qquad
\Theta_\vartheta\!\left(\sum_j A_{ij}w.y_j\right)\in\mathrm{integralForms}(\iota).
$$

The price function is common to all these local witnesses. If the clearing factors are powers of $p$, their logarithmic price is $(\sum_j e_j)\log p$. The Fourier level contribution is paid exactly once in the displayed bound.

The existing exceptional-place receiver then gives `D.IndexLe w.y δ` for the same $w$, and hence the exact literal `M48SelectedIndexSupply`. The difficult content is the simultaneous determinant-price bound for actual projected rows, not existence of some coarse clearing matrix.

B051/B052 supply relevant column, marked-operator and depth information. The missing arithmetic join must transport the applicable valuation/elementary-divisor bounds through the actual scaled inclusion, seesaw and multifold good projector, with all collision and coprimality hypotheses. The reviewed ST29–ST31 finite algebra does not establish those actual source/projector hypotheses. No proof of this remaining inequality was found in the screened source corpus or constructed in this work.

## 5. Negative controls and failed coarse route

The fixture $d=9239,\ p=535919$ was reproduced with exact integer arithmetic: both are prime, $p+1=29\cdot18480$, $p\bmod9239=57$, and $57^{4619}\equiv-1\pmod{9239}$. Also $18480p=9{,}903{,}783{,}120<64^6$. The source's coarse projected-clearance comparison contains $\mathrm{logB}^{41}-1$, not $\log(B^{41})-1$.

The resulting full-row-dimension times uniform-exponent price exceeds the selected cap; including $\log p$ preserves the failure. This rejects that coarse construction budget. It does not evaluate an actual admissible `Data` instance or rule out a cheaper clearing matrix. The quotient examples demonstrate concretely why such an optimal-index conclusion would be invalid.

[Local controls](selected_index_controls.js) execute 2,423 exact BigInt/rational checks plus one explicitly labeled floating-point omission-of-$\log p$ control. This includes 192 comparisons with independently computed minor valuations, empty/zero-dimensional families, repeated/dependent/integral rows, quotient relations, partial cancellation, nonidentity unit actions, bad-prime controls, an uncleared companion, collision accounting and one level charge. The finite lattice model is $\mathbf Z_{(p)}^d$, not the full arithmetic datum. A fresh Node run reproduced the earlier V8 receipt byte for byte.

[Scalar controls](../../verification/step4-pr333/controls_selected_prefix_budget.py) execute 19,440 exact Fraction evaluations in each of normal and optimized Python, including 3,888 zero-dimensional and 9,072 zero-complement cases. Ten isolated hypothesis omissions produce counterexamples. A separate double-index counterexample has correct cost $149\le192$, but the erroneous extra $2\delta$ raises it to 269. These are finite controls of the scalar consequence, not a proof of the arithmetic supplier.

## 6. Exact selected-index qualification gate

At the baseline, the packet's advertised `expected/s34plus/ExpectedTypes.lean` and `.github/workflows/step4-pr333-s34plus.yml` paths do not exist. The active assembly entry point is the `covolume` configuration of `qualify_assembly.py` through the paper workflow. Its selected-index conditional terminal is named in support/dependency lists, but the independent exact endpoint appended for that configuration covers the universal-normalization terminal, not the selected-index terminal.

The additive [qualify_selected_index.py](https://github.com/HMarcusWH/zeta-23-lean/blob/5a939d94c781b7f6a52ac5c4696ce0c640f75e03/verification/step4-pr333/qualify_selected_index.py) preserves the older assembly freeze and uses a separately authored literal fixture, pinned to blob `6e8176fbc4e7321550fadfe83b3bea56b3b00e58`. The full literal hypothesis is
```lean
∀ (P : Parameters) (D : Data P),
  ∃ (w : M48SelectedPrefix D) (δ : ℝ),
    δ ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget ∧
      D.IndexLe w.y δ
```
There is no explicit nonnegativity conjunct, no local prime binder preceding (w), and no substituted candidate-defined expected RHS.

The gate checks exact hypothesis equality, the exact implication to stock Mathlib `RiemannHypothesis`, required roots and forbidden old short/index/marked, old-long/height, hybrid and old-terminal roots through the existing qualification machinery. It generates six Lean negative type comparisons: missing cap, changed cap, added nonnegativity, price before datum, family after an extra local prime binder, and added RH premise. These controls are distinct from the **six Python fixture-tamper rejections that were actually run**. Nonempty output reuse is rejected without changing the prior receipt.

Use a new receipt directory and an authenticated compact source stage prepared by the existing source-preparation workflow:
```bash
python3 -B verification/step4-pr333/qualify_selected_index.py selected-index \
  "$RUNNER_TEMP/stage" "$RUNNER_TEMP/receipts/selected-index"
```
The worker expects the usual `s3-source.json` in the receipt parent, pinned Lean/Mathlib, sandbox tooling and independent-kernel/export support. It is an additive entry point, not an installed replacement workflow.

Only final `selected-index.json` records complete focused success. Intermediate `stock.json` or `alternate.json` alone does not establish that the six later controls passed. Even a complete pass would certify this conditional terminal, not its open supplier or scientific admission.

## 7. Verification evidence and limits

**No new proof body was elaborated in this run.** The exact-source blocker receipt is [focused-compilation-blocker.json](evidence/qualification/focused-compilation-blocker.json), SHA-256 `093620cf600061e08ed1b03a622a933e2bb699a57c4c836a81a8e7b892171bca`.

| Focused check | Actual result |
|---|---|
| Lean 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` | Official archive digest authenticated |
| Runtime smoke | Exit 0: a Nat equality elaborated; `Nat.add_assoc` reported no axioms |
| Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and eight manifest packages | Exact source revisions matched |
| Cache utility Lean modules | 22 setup targets built; this checks no candidate theorem |
| Native cache utility | Final bounded build timed out after 90 seconds, exit 124 |
| `SelectedPrefixBudget.lean`, blob `a27ade9defdbcc1eec1eb8fec6d410c958235267` | Exit 1 at import line 1: unknown module prefix Mathlib |
| Existing pivot module and new quotient-pivot module | Not run |
| New candidate axiom audits, exact-type controls, four-channel closure and alternate kernel | Not run |
| Full arithmetic completion/aggregate/M48 cone | Not run |

Disk exhaustion initially blocked dependency checkout. The runtime was recovered by independently checking all 12,736 installed regular files (2,381,538,669 bytes) against an identical existing toolchain, then reusing that toolchain read-only. Only this task's duplicate extraction and authenticated archive were removed. The [full per-file runtime record](evidence/qualification/runtime-readonly-reuse.json) and [summary](evidence/qualification/runtime-readonly-reuse-summary.json) are preserved.

The subsequent native cache helper did not finish, so no Mathlib proof artifacts were obtained. The scalar prerequisite probe did not enter its theorem body. This is an infrastructure blocker; no candidate theorem-body error or successful candidate axiom audit was observed. The smoke check and compiled cache helpers are not support-proof acceptance. No further build process was left running.

Baseline source controls, before the patch:

| Command/scope | Normal | Optimized |
|---|---:|---:|
| `verification/step4-pr333/test_assembly.py` | 6/6, exit 0 | 6/6, exit 0 |
| Three publication/source-policy unittest modules | 17/17, exit 0 | 17/17, exit 0 |

The four output logs and the recovered [original source-control receipt](evidence/qualification/source_control_receipt.json) are preserved byte-for-byte; the original receipt SHA-256 is `b6232c66974c02c18abf17a8d252de2e3237fda263cefd1f43f07a0057b40ff4`. An earlier explicitly [reconstructed receipt](evidence/source_control_receipt_reconstructed.json) remains preserved as such; it was prepared while the original JSON was temporarily unavailable. The sparse checkout omits only generated graph files; no complete 8,017-path source-classification claim is made from that local checkout.

New-patch source/finite controls are recorded in [source-review.json](evidence/source-review.json):

| Check | Result and scope |
|---|---|
| Initial 22-file source manifest | All local bytes matched the committed Git blobs |
| Tracked `git diff --check` | Pass |
| Focused qualifier AST/import and fixture authentication | Pass |
| Six Python fixture mutations | Rejected; not the six Lean negative controls |
| Nonempty output-directory guard | Rejected, prior evidence unchanged |
| V8/Node local lattice controls | 2,424 checks; byte-identical receipt |
| Scalar controls, normal/optimized | 19,440 evaluations per mode; identical receipt |

Receipt identities:

- Local lattice receipt: see [controls-v8.json](controls-v8.json), Git blob `fc47966b882507a37493678cc02f479fca500c7a`, SHA-256 `b15fbc1bba64ca872ae3bec5123b0438cf0a13bae0599e8e0c31bfa6f446a667`.
- Scalar receipt: `cefee5b602c7f70fdb7092c018899d14831797a92bf6cad45526d0004e574bec`.
- Qualifier Python source-control receipt: `cf3cf02d2f8385778a4ddf086e5b28d20ba461c2aff51a38f3fc134c95d8ef3e`.

The historical M48 failure is [run 48194939065, attempt 1, normalization job 147932143245](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48194939065/job/147932143245), head `315ceb513ac797cad9a51dbed0dd57b5a17fc3e3`, tree `67ee857e9b72ae4cc661fb7355757a14bee077f6`. The job exited 1 with `D.Twist` versus `D.MFoldTwist` errors. Its M48UnmarkedScale source was independently confirmed to have the same blob as the current baseline. This is a diagnosis on unchanged source; it is not a new patch compilation.

At the final recorded baseline CI observation, source-composition [run 48322792001/job 148369593866](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001/job/148369593866) had passed. Direct-S3 [run 48322795270/job 148369606562](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322795270/job/148369606562) was still in progress. Paper covolume/long/normalization and the shared period/completion/population/coverage jobs were queued. [hosted-ci-observation.json](evidence/hosted-ci-observation.json) records the exact cut. None of those baseline runs accepts the new review branch.

No current-branch exact-type receipt, arithmetic `#print axioms` audit, four-channel closure graph, independent full repeat, alternate-kernel receipt, export/graph identity, or scientific/canonical admission is supplied unless expressly listed in the narrow qualification evidence above.

## 8. Frozen 17-unit disposition

This table is a source inventory. It preserves all original unit IDs and alternatives; no new candidate root increases the denominator or promotes a unit. The [machine-readable ledger](17-unit-disposition.json) gives all planned fully qualified roots and the eight additive completion/budget/aggregate extensions.

| Frozen unit | Source disposition; qualification remains separate |
|---|---|
| S34P.01 | Generic positive-rank support body; does not establish positivity for actual Data. |
| S34P.02::aggregate-2L | Scalar cancellation body present. |
| S34P.02::old-long-3L | Separate original-long scalar cancellation body present. |
| S34P.03 | Body projects a credited hybrid receipt; independent source join remains unpaid. |
| S34P.04 | Registered strict supplier absent; hybrid alternative and conditional receivers present. |
| S34P.05::exact-long | Trace-based arbitrary-prefix body, coefficient 5/2 → 3; empty prefix/row-space branches retained. |
| S34P.05::selected-quotient | Existing body uses hybrid joint receipt; new completion adapter needs actual IndexLe on the same prefix. |
| S34P.06 | Existing supplier uses hybrid. New implication from M48SelectedIndexSupply to FullAggregateSupplier is conditional. |
| S34P.07 | Positive-rank aggregate-budget division body present. |
| S34P.08::exact | Registered strict replacement absent; conditional exact-short receiver and hybrid alternative present. |
| S34P.08::aggregate | Body inherits the hybrid aggregate supplier. |
| S34P.09 | Actual net closure cost remains unmeasured. |
| I333.S34PLUS.EXACT.C | Conditional exact-supplier → stock RH body present. |
| I333.S34PLUS.AGG.C | Conditional aggregate-supplier → stock RH body present. |
| I333.S34PLUS.T::exact | Registered strict terminal absent; selected-index and universal-normalization implications are distinct extension roots. |
| I333.S34PLUS.T::aggregate | Body inherits the hybrid aggregate supplier. |
| I333.S34PLUS.ROWPOS | Actual M47 row-positive candidate body present; separate from generic S34P.01. |

Actual row positivity, the arbitrary-prefix exact long theorem, selected-quotient supply and aggregate supply are kept distinct. A generic independent-vector rank lemma does not establish actual M47 row positivity. A conditional selected-index implication does not admit the strict supplier, exact replacement or unconditional terminal.

## 9. Retained dependencies and cost accounting

The generic quotient module adds finite-generation, maximal-valuation elimination and a call to the existing integral-span matrix construction. The aggregate module adds a scalar inequality and adapters around the existing trace period, fixed completion, row-positive reciprocal height, full Gram/Schur price and raw-main-height bound.

The period/grid/local pairing/ordinary gauge/arithmetic height sources retain **Alpöge / Claude / Anthropic** attribution and upstream source pin `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`. The new adapters do not establish independence from that geometric foundation. The generic module's intended arithmetic-free scope also requires its actual transitive closure receipt before an independence claim.

S34P.09 is **unmeasured**. No exact type/value/structural/instance closure counts, export graph hashes, or net retained/new dependency costs have been produced for the full selected-index terminal. No historical deletion count or prospective cut is reported as a saving. Compiler acceptance of a scalar support theorem would not pay those arithmetic closure costs.

On this review branch, the original source seals remain byte-identical:

- `STEP4_SUCCESSOR_SCOPE.json`: SHA-256 `35ab998af3e0650d68613bada6089b86897a47ba8cee6f54681ed8f5b0784b8c`.
- `STEP4_PUBLICATION_SCOPE.json`: SHA-256 `53fc13e1fba9e24339e3670da924f021d430856e615faa88a0278591ff3e7ff1`.
- `DECEMBER_PUBLICATION_SCOPE.json`: SHA-256 `30a01767160bf2b4728daea45b1f6595dd12bc91eaf67c90d5c97c21178bc936`.

These seals describe the original baseline. They have not been rebound or asserted to accept the proposed tree. The concurrently advanced PR has newer publication/successor seals; the old copies in this isolated branch must not overwrite those newer seals during composition.

## 10. Integration dependencies

The branch is a reviewable proposal. Shared M48 edits are isolated here for S4 owner coordination, with the old/new blobs above; they were not integrated into a shared branch. S4.Q/S34 integration must retain the literal selected family, common period, actual fixed completion and fitted twists used by the new adapters.

A composition needs to accept the shared twist-interface repair, compile its dependent M48 cone, then compile the selected-prefix completion/aggregate cone and run the focused exact terminal qualification. The existing full arithmetic stage and its remaining source failures are not bypassed by the small-module tests. Original replay pins and seals require the established composition process against the latest PR head. The final observed `95a28236` update has no overlapping changed path, but its source/CI evidence was not replayed here. The strict target and original manual holds stay open until the actual determinant-budget supplier and all required qualification/admission evidence exist.

Relevant primary research read: [master revision 2](https://docs.google.com/document/d/1R-Ru1kO-GXyQ3plSmT8zx-G1zppSNEtX/edit), [reviewed specification](https://docs.google.com/document/d/1kcU6n2hIe9GR8Crp_oQG2h9q6bzSy7sk/edit), [M48](https://docs.google.com/document/d/1trg5GdxfmvT9QrsWY-dSDplesYZtEqWI/edit), [M49](https://docs.google.com/document/d/1OGYlEQgwGMfkC8N_6aDkLqLNbgk4xNea/edit), [B051](https://docs.google.com/document/d/16V7G-ElxHIlD-XwSFNGrrvof2j-6ITIpfy1q1quIBTM/edit), [B052](https://docs.google.com/document/d/1eCpW5CjpVDjRZYM0Trmoa7bsog4yYuL_Eq24FN-l61I/edit), [B053](https://docs.google.com/document/d/1GWcrRcxN-08njKSI2sj4McXiiQ-k6yOdOrvU5EVBVkY/edit), [ST29](https://docs.google.com/document/d/1kvtSxzn6HtqQi3Umq6ZmbuAM2vafQOno/edit), [ST30](https://docs.google.com/document/d/1I30GuCEh7o6Lz6EtX4j9wOcU1rdXHDbV/edit), and [ST31](https://docs.google.com/document/d/1tCiWB5zLu2LFz61DU6SAyhO68Ul0mHpj/edit). The detailed [mathematical report](math-research.md) records the local algebra, source-specific limitations and controls.
