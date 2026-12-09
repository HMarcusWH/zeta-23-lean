# S4.Q fixed-prefix completion — review handback

**9 December 2026. Two Init-only M55 arithmetic lemmas passed fresh stock compilation, independently frozen exact-type checks, axiom checks and declaration-closure extraction twice. The actual Data wrappers and common-prefix constructors remain UNCOMPILED. Independent Q07/Q08 closure remains OPEN; none of the original eleven units is promoted.**

This contribution supplies a checked arithmetic core and source proposals for an explicit common clearing integer and a common-period/common-fit handoff. The broader arithmetic run stopped before checking any new root. Alternate-kernel preflight was blocked by the required sandbox. Supplier qualification, canonical admission, scientific admission, RH, C1 and the original Step 4 holds remain unchanged.

## 1. Exact source and evidence scope

| Identity | Value |
|---|---|
| Review branch | `research/s4q-common-prefix-review-20261209` |
| Latest authored source / core-checked commit | `c8b7a08c8320fda12c91a262bd2f1590dd147f8e` |
| Latest authored tree | `08096815180dc973b8eef41116eea08036f3bd7e` |
| Earlier full-context staged candidate | `dc0846a2a4743f69b3ac1bfb9a1c0ed316692ce0` |
| Earlier candidate tree | `b3397f61e3e763574fbc348f933e46006707ea61` |
| Audited PR baseline | `35de178dbbca5700ec884f368ec7849075a296fe` |
| Common-prefix data/expected-source freeze | `853493979792613cf2985664b76de3a96502e52c` |
| Common-prefix expected-source blob | `3f83d8c14f0041434e5b29a9efc6034c554bd599` |
| Frozen common-prefix data blob | `d18f14f93b4cbc35df767428d08f2b11cd4a665b` |
| Arithmetic-core expected-source freeze | `13be9218945a27c878ad46d288a9e788db0885f7` |
| Arithmetic-core expected-source blob | `4b8c3cade4b388e44e5fea71bd96d1d994ddc963` |
| Arithmetic-core source blob | `249e93938c9c04c7777fad23e0958d32100beb77` |
| Revised actual-Data helper blob | `c25d1b17544a9de6de117145eb999ba6a8521c18` |

The arithmetic fixture was committed before its proof module; the common-prefix fixture and data were committed before their three constructor bodies. The core runner verified its freeze ancestry, exact fixture bytes and the absence of the core proof source at that freeze. The original `CONTRACTS.json` blob `35e3a76164f898cb8fac8183827d52e953d46e92`, original expected fixtures, compiler pins and global claim flags are unchanged. See the [core preflight](evidence/core-stock/preflight.json) and [stock receipt](evidence/core-stock/m55-clearing-arithmetic-stock.json).

The latest live [PR #333](https://github.com/HMarcusWH/zeta-23-lean/pull/333) head observed in the preserved snapshot is `95a2823664d175d2fb302787270ab95ae48693bc`, open and draft, with base `f6471f0e2027e2aaaca1315e0768826ee01e5840`. Its four-commit, six-path delta from the audited baseline contains one mathematical source repair: the explicit implicit-modulus argument in `CharacterRampLine.lean`, blob `c8d333285c8a1de8c1967ab4b131c8d8e79ae9ed`. The other changes concern publication, source seals and workflow; S4Q, M48, M55 and period sources are unchanged in that comparison. These are timestamped observations, not live-head qualification. See the [source comparison](evidence/ci/pr333-baseline-to-live-95a282-20261209.json).

The two-root receipt is bound to `c8b7a08c…`. Authentic v6 source preparation, earlier assembly controls and the interrupted full-context run are bound to `dc0846a…`. **The earlier source-stage authentication does not authenticate the complete later composition.** Integration onto the live PR requires the existing composition process and checks of that resulting source; historical seals and receipts must retain their original identities.

## 2. Completed arithmetic-core checks

[M55ClearingArithmetic.lean](../../../Zeta23Arithmetic/Research/Step4Compression/Continuation/M55ClearingArithmetic.lean) imports only `Init`. For natural numbers it proves that

```text
A != 0 and d != 0 imply A^(2*f*(R*R)) * (A*d)^B != 0;
u <= R, v <= R and b <= B imply
  A^(2*f*(u*v)) * (A*d)^b divides A^(2*f*(R*R)) * (A*d)^B.
```

The proofs use named natural-number lemmas. The divisibility result has no nonzero-base premise. Its rank estimate is `u*v <= R*R`, followed by monotonicity of the first exponent and divisibility of powers; the product-divisibility lemma combines the two factors.

The [aggregate receipt](evidence/core-stock/m55-clearing-arithmetic-stock.json) records `TWO_FRESH_STOCK_TYPE_AXIOM_CLOSURE_PASSES`. Each build started with zero project objects, elaborated the frozen fixture before the candidate, and used the unchanged exact-type challenge, allowed-axioms parser and four-channel declaration exporter. The arithmetic core and fixture source hashes are respectively `6af32952305a2490ce84d0126399b077d394d38c16aded86a520fb5937768d91` and `329f0c0d8bd37435263e036a8456edb2c7ce17a344d6997482017521995d4a89`.

| Root in `Zeta23Arithmetic.Research.Step4Compression.Continuation` | Independent expected proposition | First / fresh repeat | Axioms | Closure size |
|---|---|---|---|---|
| `m55_clearing_product_ne_zero` | `Step4PR333Expected.M55ClearingArithmetic.Nonzero` | Exact type passed / passed | `propext` only | 179 declarations |
| `m55_step_product_dvd` | `Step4PR333Expected.M55ClearingArithmetic.Divides` | Exact type passed / passed | `propext` only | 223 declarations |

The union closure contains **271 declarations**. Both passes report 969 type-reference, 1519 value-reference, 121 structural-reference and 371 instance-reference edges, with graph SHA-256 `dc5084449bae29472dbcadf726b681e082f1b5abdb270a9a36c587cbc37d394f`. Origins are Init modules and the two new roots; no other project declaration or Mathlib module occurs. The [first](evidence/core-stock/first/receipt.json) and [repeat](evidence/core-stock/repeat/receipt.json) receipts record matching closure and object digests. Both runs also rejected the intentionally wrong exact type and the forbidden-axiom parser control.

The initial harness attempt completed both positive root checks, then stopped because its negative control referred to the expected fixture by an unqualified name. The corrected runner qualified that name; the mathematical source was unchanged. The successful result comes from a new output directory containing the complete first and repeat passes. Its runner SHA-256 is `6f4415e60f0714aba4ddd546a9221c1eb2a82c4dc51ce17961186072962f8523`.

Both passes used Lean 4.35.0, full commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and the existing compact elaboration profile. The receipt binds the compiler executable and Init object hashes. These are two fresh builds in the same execution environment; they do not supply a separate alternate-kernel result or qualify the actual Data wrapper.

### Runtime provenance and alternate-kernel boundary

The official Lean 4.35.0 Linux archive was downloaded: **594,481,375 bytes**, SHA-256 `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`, matching the official release asset metadata. See the [archive receipt](evidence/core-stock/lean-4.35.0-archive-receipt.json).

**Installed-runtime authentication: PASS.** After verifying the complete compressed archive, the comparison matched all **12,770 selected installed members**: 17 binary entries, 35 shared libraries and 12,718 Lean object parts. It checked 2,832,962,164 content bytes, found no extra selected artifacts or errors, and confirmed the selected runtime remained stable during comparison. The [runtime receipt](evidence/core-stock/runtime-receipt.json) records the exact profile and result. The [compressed member ledger](evidence/core-stock/runtime-members.jsonl.gz) has uncompressed JSONL SHA-256 `6189149fcdc75936e1374af4d88b384b4ec1e69d8d17a9a53cfcd5f8fa259520`.

This authenticates the selected installed bytes and file/link layout at the recorded observation. Static libraries, C sources and headers, source files, system libraries outside the toolchain and sandbox operation are outside the profile; it is not authentication of the complete file tree or an alternate proof check.

The unchanged alternate-checker preflight passed its user-namespace probe but failed the actual bubblewrap probe with `bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted`. No alternate kernel checked these roots, and the sandbox requirement was not weakened. Tool hashes and the exact failure are preserved in [checker-environment.json](evidence/core-stock/alternate-preflight/checker-environment.json), [userns-probe.log](evidence/core-stock/alternate-preflight/userns-probe.log), and [bwrap-probe.log](evidence/core-stock/alternate-preflight/bwrap-probe.log).

## 3. Actual-data and common-prefix source proposals

### Explicit M55 clearing in the actual context — uncompiled

For a fixed actual datum, the proposed witness is

```text
A = gProd ^ b1;  R = 2 * n(m);  B = b1 * r^4;
nu_step = A^(2*f*(R*R)) * (A*d)^B.
```

The revised `Data.m55_step_clearer_ne_zero` calls the checked nonzero core. `Data.m55_step_clearer_dvd` passes the existing bounds on both end-index ranks and the actual box count to the checked divisibility core. The clearing formula and both wrapper public types are unchanged. The integer is fixed before the twist, local field, input pair or selected prefix; no local-unit assumption is added.

The proposed `M55ActualInvariants` adaptation retains the branching-character factor and both chain factors:

```text
Nint = (product_tau (A*N1)^(m*abs(L_tau))) * (nu_step^m)^2.
```

Its public statement and allowance `Nint <= exp(x^99*b^2)` are unchanged. Its proof unfolds the explicit witness and reuses the actual rank/box and logarithmic estimates. **The wrapper and full invariant have not been compiled in this review.** Checking the general natural-number core does not check these instantiations or discharge their arithmetic dependencies.

This source change makes a proposed common witness and its datum-only dependence explicit. No failure of the old metavariable inference was established, and no elaborated equality between its old inferred term and the new named expression is claimed.

### Common-period/common-fit handoff — uncompiled

The source bodies are available at these exact declarations:

| Fully qualified constructor | Source |
|---|---|
| `Zeta23Arithmetic.Research.Step4Compression.S4Q.fixed_prefix_receipt_of_relative_span` | [CommonPrefixQuotientReceipt.lean](../../../Zeta23Arithmetic/Research/Step4Compression/S4Q/CommonPrefixQuotientReceipt.lean) |
| `Zeta23Arithmetic.Research.Step4Compression.S4Q.common_prefix_receipts_of_relative_spans` | The same proof module |
| `Zeta23Arithmetic.Research.Step4Compression.S4Q.trace_common_prefix_quotient_receipts` | [TraceCommonPrefixQuotientReceipt.lean](../../../Zeta23Arithmetic/Research/Step4Compression/S4Q/TraceCommonPrefixQuotientReceipt.lean) |

The indexed record is `Zeta23Arithmetic.Research.Step4Compression.S4Q.CommonPrefixQuotientReceipt`, defined in [CommonPrefixQuotientData.lean](../../../Zeta23Arithmetic/Research/Step4Compression/S4Q/CommonPrefixQuotientData.lean).

The source construction fixes one period `c` and one fitted family `θ` before quantifying over prefixes. For every supplied literal `y : Fin n → D.rows`, estimates `V, δ`, and the original independence, index and uniform covolume certificates, it returns

```lean
Nonempty (CommonPrefixQuotientReceipt D c θ n y V δ)
```

The relative-span hypothesis remains explicit in the conditional constructors; the trace constructor uses the existing common relative-period source. After completing a supplied prefix, the proof changes only the fitted-family field and its proof in the M49 record. Generator integrality and prefix-index conditions already quantify over eligible twists, so the actual complement, generators, period, index sequence, independence, dimension equation and uniform covolume fields remain intact.

The period, fitted family and derived `m49Gamma D c θ` are common across prefixes. A complement and index-loss sequence belong to each prefix's chosen receipt; no single completion for different prefixes is asserted. Within a receipt, the same completed rows serve every conjugate and local embedding, and both recombinations charge the same index-loss sequence. Empty prefixes remain allowed; full prefixes have empty complements by the dimension equation. The full-covolume method uses Fischer without a Schur inverse, while the Schur method retains its nonzero-prefix-determinant hypothesis.

For witness-sensitive S34 work, retain `r : CommonPrefixQuotientReceipt D c θ n y V δ`. Its `full_covolume` and `schur_price` methods use the literal `y ⊕ᵥ r.completion.z`; `gamma_eq` identifies its gamma; `recombine_pair` uses the external `θ`, that gamma, the actual complement and `r.completion.e` at both embeddings; `forward_height` bounds `fun ι => D.𝔷 (θ ι) / D.𝔷 1` directly.

The `quotient` and `height_receipt` methods project to the original existential `FullQuotientCompletion` and `HeightReceipt` propositions. They preserve internal witness coherence but forget the external witness identities in their types. Constructing the height witness with the original `θ` does not export that equality after an independent existential unpacking. Consumers needing shared witnesses should retain `r`: its fixed-`θ` fit follows from `fit_eq` and `completion.fit`, its nonzero volumes from `m49_vol_nonzero`, and its reciprocal height from `D.heightLe_volume_ratio_sq` at that fit, together with `r.forward_height`. Project to the existential interface at a receiver that needs existence alone. No frozen-type change is required.

## 4. Full-context validation outcome

### Authentic source stage and assembly controls at `dc0846a…`

The v6 preparation retained the original strict, compact, parent-source, frontier and overlay validations. Authentic Git objects supplied historical trees; all five reused historical worktrees passed exact-head, clean index/worktree, selected-byte and mode checks. The handoff verified all five then-current review Lean files and recorded **zero project `.olean` files**. The common-prefix fixture was intentionally not yet staged: its runner was to copy the frozen bytes and elaborate them before the three constructor bodies. See [prepared-stage.json](evidence/source-stage/receipts/prepared-stage.json), [source-handoff.json](evidence/source-stage/source-handoff.json), and [reused-worktree-verification.json](evidence/source-stage/receipts/reused-worktree-verification.json).

| Compact-stage identity | Value |
|---|---|
| Lean | `leanprover/lean4:v4.35.0`, full commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `lakefile.toml` SHA-256 | `8f8e65664a425e1b6d3d1323d1e41df5ba7c603b7bdabe3976ddd7f253aeb272` |
| `lake-manifest.json` SHA-256 | `df11d74a0233c7f14b55b57c4369c6d9adfff1b3cee1d2b6c196be28b7e713ba` |
| Prepared-stage receipt SHA-256 | `3dfa5f8faf555d4a44131082614dc95c87bc94998abe0d3d7006ee78755aacdf` |

The complete v6 source receipts are preserved in [receipts-v6.tar.gz](evidence/source-stage/receipts-v6.tar.gz), with [member hashes](evidence/source-stage/receipts-v6-archive.json). Its SHA-256 is `17777ab00277710360d6c000ab4bb048b4891aa4fa1fc6aa8a4c2119544c126c`. The earlier session-archive identities remain in the [historical inventory](evidence/source-stage/evidence-archives.json). The preparation records `original_historical_validators_modified: false`; candidate composition-policy admission, proof acceptance and scientific admission remain false.

The unchanged candidate assembly test suite passed **6 tests under normal Python and 6 under optimized Python** at `dc0846a…`. The [normal log](evidence/source-stage/review-assembly-normal.log) and [optimized log](evidence/source-stage/review-assembly-optimized.log) have SHA-256 digests `f72075f0cbde94b54f2a36a808eaaaf46938eb3ad5810233128ef5ca46600955` and `70578e5c0e420cec0cd5fd36bacbe848d5c8519e298bb857fdda7e998202ec41`. These are assembly-control results, not Lean proof acceptance or admission of the later composition.

At current authored head `c8b7a08c…`, the suite was rerun and again passed **6 normal and 6 optimized tests**, both with exit 0. See the [current normal log](evidence/core-stock/assembly-normal.log) and [current optimized log](evidence/core-stock/assembly-optimized.log). The only working-tree change was the qualification runner's negative-fixture name correction; no Lean source changed. These source-control checks remain distinct from authenticating or compiling the complete new composition.

### Full-context stock run stopped before new roots

The full-context run at `dc0846a…` was deliberately interrupted at **17:23:36 CET (16:23:36 UTC), 9 December 2026**, with process exit 130. The retained dependencies `Base` and `ZpowSum` completed in 829 and 833 seconds respectively. The run had reached **zero new-root checks**, no common-prefix fixture elaboration, no constructor exact-type checks and no new-helper axiom checks. No Lean theorem error was observed. The [interruption receipt](evidence/full-context/interruption-receipt.json) preserves the two inherited object hashes and logs.

| Full-context obligation | Recorded outcome |
|---|---|
| Actual `Data.m55_step_clearer_ne_zero` / `Data.m55_step_clearer_dvd` | Uncompiled; no actual-wrapper axiom result |
| Common-prefix frozen expected fixture | Not elaborated in the interrupted run |
| Three common-prefix constructors | Uncompiled; zero exact-type checks |
| Adapted `m55_local_invariant_supply` | Uncompiled; no invariant axiom result |
| Full-context declaration closure and alternate kernel | Not obtained |

The successful core checks in section 2 are separately source-bound work. They do not fill any row of this table. The original shared period, relative-period, Q07/Q08/Q09 and terminal checks remain separate. The preserved [CI snapshot](evidence/ci/ci-baseline-35de178-20261209T161331Z.json) records baseline source-composition success, a running period job, queued relevant completion jobs and a cancelled contract replay; it supplies no new S4.Q independent-supplier receipt. Its unrelated S34S.01 alternate-kernel success does not qualify these new roots.

## 5. Original obligations and epoch routing

### Q01–Q03 and Q06 use the host epoch

The executable registry routes Q01–Q03 and Q06 through `generic / original`, hence the `host` lock. Only `compact` and `calibration` use the compact lock.

| Original support roots | Required Lean | Required Mathlib |
|---|---|---|
| `gram_block_schur_quotient_det`, `psd_gram_singular_prefix_det_zero`, `quotient_gram_det_le_trace_power` | `leanprover/lean4:v4.33.0-rc2` | `51e6992efd06126df61a496bebf8f49482a4e129` |
| `quotient_priced_scalar_bound` (Q06) | `leanprover/lean4:v4.33.0-rc2` | `51e6992efd06126df61a496bebf8f49482a4e129` |

Their expected propositions are `Step4PR333Expected.Matrix.Q01`, `.Q02`, and `.Q03`. `MatrixExpected.lean` is frozen at `62eba989e2d3c3ef3a691ed594ddd0792fb7a3ed`, blob `38b86b224a598a01de0c0373ec32d646abe1e94a`; `QuotientCovolume.lean` has blob `0a4fe66a43d170c15262d15bad94354371aad825`. Both import only Mathlib and avoid the arithmetic project cone, but a 4.35.0/`56a005…` check cannot count as their original generic qualification. The abstract `compact_native` contract label does not override executable routing. A focused check of these four roots would not replace the unchanged generic/original workflow's 42-root denominator. See the pinned [SOURCE_LOCK](https://github.com/HMarcusWH/zeta-23-lean/blob/dc0846a2a4743f69b3ac1bfb9a1c0ed316692ce0/verification/step4-pr333/SOURCE_LOCK.json), [CANDIDATES](https://github.com/HMarcusWH/zeta-23-lean/blob/dc0846a2a4743f69b3ac1bfb9a1c0ed316692ce0/verification/step4-pr333/CANDIDATES.json), and [replay routing](https://github.com/HMarcusWH/zeta-23-lean/blob/dc0846a2a4743f69b3ac1bfb9a1c0ed316692ce0/verification/step4-pr333/replay_successor.py).

Q06 uses the independently expected proposition `Step4PR333Expected.Generic.S4Q06`. Its scalar source imports Mathlib; its generic expected fixture also imports the existing common definitions. None of these host checks is supplied by the two Init-only checks. The exact seven executable S4.Q candidate rows and four absent supplier/terminal rows are recorded in [s4q-executable-routing.json](evidence/source-stage/s4q-executable-routing.json).

### Completion budget and remaining independent supplier

The existing Q08 body is `shared_targets_via_m48_hybrid.2.2.2.1`; Q07 projects its full-completion fields and Q09 applies the quotient height/scalar receiver. Their budget derivation retains the same literal prefix and values and does not assume star. With `d = n+k`, `L = logB*budget`, and `H = mainHeight`, the original hypotheses, including positive `n` and `64 <= logB`, give

```text
(2*d+n)*L + 2*delta + k*(b^3/4-H) <= (23/2)*n*L
Q + k*g <= k*b^3/4
(23/2)*n*L <= 12*n*L <= n*logB^2*budget.
```

The independent obstruction remains a qualified proof of the existing proposition

```lean
∀ (P : Parameters) (D : Data P),
  Nonempty
    (Zeta23Arithmetic.Research.Step4Compression.Continuation.M48Normalization D)
```

through the permitted independent dependency mechanism. The existing hybrid candidate is already a source inhabitant of this type. An independent derivation must supply one `q : ℚ` with `0 < q` and one `S : Set D.ramifiedColumns`, with `S ⊆ D.integralRamified` and `span ℂ S = ⊤`. The short-norm bound applies to each member of `S`, every translate and every embedding `σ`, at the original threshold `exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget)`.

The index bound applies to every eligible finite row family from the **entire integral source scaled by the same `q`**. Its exact field is

```lean
index_bound : ∀ (t : Finset D.G) n (y : Fin n → D.rows),
  (∀ i, y i ∈ Set.image2 (fun s φ => m48ScaledMap D q s φ)
    (t : Set D.G) D.integralRamified) →
    D.IndexLe y (t.card*finrank ℂ D.Column*D.budget)
```

See [M48ShortWitnessData.lean at the authored source](https://github.com/HMarcusWH/zeta-23-lean/blob/c8b7a08c8320fda12c91a262bd2f1590dd147f8e/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ShortWitnessData.lean). The current served/level-prime index branch retains `exists_indexDvd_Bmu_divisible`; neither the general clearing lemmas nor the common-prefix record remove that dependency.

The executable C candidate is `Zeta23Arithmetic.Research.Step4Compression.S4Q.rh_of_quotient_completion_supplier_full` in [FullClosure.lean](../../../Zeta23Arithmetic/Research/Step4Compression/S4Q/FullClosure.lean), compared with `Step4PR333Expected.FullDefect.S4QC`. The latter states the Q08 full-supplier target implies RH. This wrapper converts full receipts to the original `rh_of_quotient_completion_supplier` receiver in `ConditionalClosure.lean`; both remain conditional. The original planned anchor and the executable wrapper are recorded separately.

| Original unit | Disposition in this handback |
|---|---|
| S4.Q01 | Existing projector/residual-Gram/Schur support candidate; host qualification not supplied |
| S4.Q02 | Existing singular-prefix determinant-zero support candidate; host qualification not supplied |
| S4.Q03 | Existing trace-power and empty-block support candidate; host qualification not supplied |
| S4.Q04 | Existing actual all-embedding covolume receiver; no promotion |
| S4.Q05 | Existing determinant/height receiver; no promotion |
| S4.Q06 | Existing scalar completion proof; host qualification not supplied |
| S4.Q07 | Hybrid full-completion projection; independent supplier OPEN |
| S4.Q08 | Hybrid common completion and budget; independent supplier OPEN |
| S4.Q09 | Existing receiver from hybrid Q08; independent replacement unqualified |
| I333.S4Q.C | Registered full-supplier conditional wrapper; no promotion |
| I333.S4Q.T | Terminal includes the M51 selector and upper-transfer chain; no scientific admission |

The retained arithmetic attribution is Alpöge / Claude / Anthropic, `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. Trace completion still uses the actual grid surjection, period climb, short-grid span, dual tests and M55 invariant. Explicit clearing retains vacuum/jet divisibility and rank/box estimates; the height arguments retain M49 determinant and reciprocal-height machinery.

Removing a direct `JointCompletion` import leaves its transitive presence through existing M49 data. No terminal proof value is explicitly called by the new constructors, but their declaration-level type/value/structural/instance audit is still unperformed. The completed Init-only core audit establishes its own much smaller dependency statement. Cost exponents and absent direct endpoint names do not establish independence of the full supplier.

The separate historical [M48 job 147932143245](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48194939065/job/147932143245) reported a `Twist`/`MFoldTwist` mismatch. Its `M48UnmarkedScale.lean` blob remains `abd20189002c3b559241f2182ebe95c88bd6781a`. That is historical failure evidence plus unchanged source identity; this review did not replay or repair that module. It was absent from the source-import map of the interrupted common-prefix run, so it is not the reason that run stopped.

## 6. Integration handoff

Preserve the two-root receipt as a completed, narrowly scoped stock result. Recompose the latest authored delta through the existing source policy before building the full actual-data and common-prefix modules; retain the frozen fixtures and elaborate the common-prefix fixture before its three constructor bodies. Obtain their exact-type, axiom, declaration-closure and required repeat evidence, and run alternate checking in an environment where the unchanged sandbox preflight succeeds.

For S4/S34 consumers, retain the indexed `CommonPrefixQuotientReceipt` while identities matter and project to existential interfaces only when the receiving argument needs existence alone. Keep the independent M48 normalization obligation explicit. Qualify the exact eventual live-head composition without relabelling historical seals, changing the original eleven-unit denominator or promoting a terminal claim from the arithmetic-core result.

### Reproduce the checked arithmetic core

From the repository, with the authenticated Lean 4.35.0 installation and a new output directory:

```bash
python3 -B verification/step4-pr333/s4q-review-20261209/qualify_m55_clearing_arithmetic.py \
  --repo "$PWD" \
  --head c8b7a08c8320fda12c91a262bd2f1590dd147f8e \
  --prefix /path/to/lean-4.35.0-linux \
  --compact-lakefile verification/step4-pr333/s4q-review-20261209/evidence/source-stage/lakefile.toml \
  /path/to/new-output
```

This focused command needs no Mathlib build. Its two fresh output stages cannot inherit project objects. The checked runner, compiler-runtime authenticator, dependency graphs, individual logs and hash inventory accompany this report. Source-stage preparation and the interrupted full-context receipts retain their earlier commit scope.

The [artifact index](artifact-index.json) records the exact bytes and SHA-256 of every delivered report, script, graph and receipt.
