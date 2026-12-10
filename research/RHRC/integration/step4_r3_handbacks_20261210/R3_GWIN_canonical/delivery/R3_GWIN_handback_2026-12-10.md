# R3 GWIN — exact arithmetic prime-power ingredient and qualification handback

**10 December 2026 · R3-08 · isolated research delivery · no scientific admission**

## Result and boundaries

This delivery implements the exact difference between the von Mangoldt sum and the prime-only logarithmic sum in an arithmetic progression. The candidate compiled unchanged on its first attempt. The four new roots passed literal type/universe/binder checks, axiom and full dependency audits, a fresh stock-kernel replay through named exports, and an exact byte repeat. Four literal theorem declarations package one arithmetic contribution: the difference identity, its nonnegativity, the uniform finite bound, and eventual absorption into the required Vinogradov–Korobov envelope. A fresh check of the two existing Round 2 decay/boundary roots was attempted, but its command/result receipts could not be completed after a workspace-capacity failure. They are not counted as new mathematics or as newly qualified roots.

The actual `FixedModulusAPVK` arithmetic supplier remains **OPEN_MATHEMATICS**. The result discharges the prime-power conversion required by a prime-only route; the deep prime-only progression estimate remains unformalized. Family003 has fresh source-authentication evidence but no new target proof qualification. The original seven GWIN dispositions remain unchanged. `proof_acceptance=false`, `independent_supplier_admitted=false`, and `RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` are retained.

A concurrent independently published implementation at `bd979d45d5fa19747ee43ecaf3194d845619a4f5` proves the same arithmetic contribution with three declarations. This delivery is a corroborating alternative implementation with separate source and verification provenance. Its four declarations must not be added to that implementation's three as seven independent mathematical advances. The proposed short IDs also collide: use immutable head plus fully qualified theorem name until central review chooses a canonical interface.

## 1. Immutable source and independent fixture

| Identity | Exact value |
|---|---|
| Assigned base | `9f62bf89b4e86adcdfea155c2322859bed000bdd` |
| Assigned tree | `5065d9c3573765299fa37fc03ae72edc8f6b9a4d` |
| Independent literal fixture freeze | `82c516d17d5cb4c5f27787761d86d1ab9b8d7c35` |
| Local source commit | `95054745f3f510d528bde777fab0f15ddb7103bc` |
| Local source tree | `44e6764aed1714e6679ba40aa0c998f19e922715` |
| Local isolated branch | `research/step4-r3-gwin-residue-20261210` |
| Live PR head observed before and after the work | `832323de1f765f7a8f703ef5ff3e74a9a7a162e9` |
| Main observed | `f6471f0e2027e2aaaca1315e0768826ee01e5840` |

The live PR was open, draft and unmerged. Its four-commit/eight-path change from the assigned base contained no GWIN paths. This work remains based on the assigned commit; the receipts are not transferred to the live composed head. No PR333/main change, merge, registry update, source-seal update, protected-product edit, or duplicate CI launch was performed.

The parent authored expanded literal propositions before the separate proof author wrote the candidate. The fixture imports no project candidate. It was committed before implementation and remained byte-identical throughout. Its SHA-256 is `eb33b3ecffe1985381ec86f2dacfeee4eb28e49a112c4b47f57cbcc06e4cabba`; Git blob `22eae713e66e721cbe6cfb177941352a1ddd1fb7`; 1,952 bytes. The candidate SHA-256 is `50e252bd31e1079a6ae70ce3d5fe04e191f1f5e09d75b9ef0aabeb090b45d8dd`; Git blob `04ed23bba4941b7521b8eb62fcc6b3a91b0bb834`; 4,400 bytes.

There are exactly four added paths relative to the assigned base: `ResidueClassPrimePower.lean`, its literal expectation, fixture provenance JSON, and a proposed supplemental root map. No existing source file changes. The patch was applied to an isolated Git index loaded from the assigned base; its resulting tree equals the exact source tree above. The evidence includes a 2-commit Git bundle so the fixture/source ancestry can be reconstructed without a published branch.

An attempted GitHub branch publication was rejected by automatic approval review because it did not recognize authorization to share the payload with that destination. No alternative publication route was attempted. Readback then showed the proposed branch name occupied by the concurrent implementation; the local branch was renamed to the collision-free name above. The patch and requested delivery files are the handoff. One unreferenced GitHub tree created earlier during an executor outage did not create a commit or branch and is not the source lineage.

## 2. Exact arithmetic contribution

For `q : ℕ`, `a : ZMod q`, and real `x`, define the actual finite sums

\[
\Psi_{q,a}(x)=\sum_{n\in\{1,\ldots,\lfloor x\rfloor_+\}}
  \mathbf 1_{n\bmod q=a}\,\Lambda(n),\qquad
\Theta_{q,a}(x)=\sum_{n\in\{1,\ldots,\lfloor x\rfloor_+\}}
  \mathbf 1_{n\text{ prime},\ n\bmod q=a}\,\log n.
\]

Both use exactly `Finset.Icc 1 ⌊x⌋₊`, the convention required by the existing target. They are defined as `residuePsi` and `residueTheta` in `Zeta23.Step4Compression.Analytic.GWIN`.

| Root in that namespace | Literal expected proposition | Actual premises |
|---|---|---|
| `residue_psi_sub_theta_eq_sum_nonprime` | `R3GWINExpected.correctionIdentity` | All `q`, `a`, `x` |
| `residue_psi_sub_theta_nonneg` | `R3GWINExpected.correctionNonnegative` | All `q`, `a`, `x` |
| `residue_psi_sub_theta_le` | `R3GWINExpected.correctionBound` | `1 ≤ x` |
| `residue_prime_power_absorption` | `R3GWINExpected.correctionAbsorption` | `0 < c` |

The identity is

\[
\Psi_{q,a}(x)-\Theta_{q,a}(x)
=\sum_{1\le n\le\lfloor x\rfloor_+}
  \mathbf 1_{n\text{ nonprime},\ n\bmod q=a}\,\Lambda(n).
\]

Every summand is nonnegative. Removing the congruence restriction increases this sum, and the resulting unrestricted sum is the exact Chebyshev difference. Thus, for `x ≥ 1`,

\[
0\le \Psi_{q,a}(x)-\Theta_{q,a}(x)
\le 2\sqrt{x}\log x.
\]

The proof uses the actual arithmetic facts `ArithmeticFunction.vonMangoldt_apply_prime`, `Chebyshev.psi_sub_theta_eq_sum_not_prime`, and `Chebyshev.psi_sub_theta_le`, not a hypothesis standing in for the desired progression bound. The conversion from `Icc 1` to `Ioc 0` is proved explicitly. No positive-modulus or reduced-class assumption is needed for this correction; even `q=0` and nonunits are legitimate finite-sum parameters. This wider domain does not extend the published PNT theorem to those cases.

Define the target rate

\[
V_c(x)=\exp\left[-c\frac{(\log x)^{3/5}}
 {(\log\log x)^{1/5}}\right].
\]

For every `c>0`, the final theorem proves

\[
\forall^{\infty} x\to+\infty,\quad
\forall q\in\mathbb N,\ \forall a\in\mathbb Z/q\mathbb Z,
\quad |\Psi_{q,a}(x)-\Theta_{q,a}(x)|\le xV_c(x).
\]

The eventual threshold is selected **before all moduli and classes**. This follows by instantiating the existing R2 `fixed_power_log_absorption` with `C=2`, `beta=1/2`, and `B=1`. The strict inequality `beta<1` is retained. The existing `linear_error_not_absorbed` explains why replacing it with `beta≤1` is invalid. The new arithmetic estimate therefore discharges a real premise in the prime-only conversion, while reusing the already integrated real-analysis result.

## 3. Qualification interpretation

The following phase table is generated from completed raw receipts.

| Phase | Actual outcome | Evidence path |
|---|---|---|
| Compiler/runtime identity | Pinned 4.35.0; 12,770 runtime members authenticated | runtime-recheck-after-recovery/receipt.json |
| Four new roots: stock literal/universe/binder/axiom checks | STOCK_EXACT_PASS / STOCK_EXACT_PASS | qualification-final/fourA/result.json; fourB/result.json |
| Four-channel dependency closure | CLOSURE_PASS / CLOSURE_PASS | qualification-final/fourA/closure-audit.json; fourB/closure-audit.json |
| Fresh stock kernel via named-term export | NARROW_EXPORT_FRESH_STOCK_PASS / NARROW_EXPORT_FRESH_STOCK_PASS | qualification-final/fourA/result.json; fourB/result.json |
| Exact source/object/closure repeat | REPEAT_PASS | qualification-final/fourA-fourB-repeat.json |
| Exploratory full-import fresh checker | Executed; exit -9 after 297s; no acceptance | qualification-exploratory/attempt-01/fresh-stock-kernel.command.json |
| Original R2 gwin-decay fixture retry | Interrupted receipt; exit unrecorded after ENOSPC; emitted objects retained | qualification-exploratory/finalA/ |
| Independent dependency rebuild | NOT_RUN; authenticated cache reused | evidence/cache-extract-recovery.json |
| Actual alternate checker | BLOCKED_ENVIRONMENT; Bubblewrap preflight failed | family003/alternate-preflight-invocation.json |
| Production composed-stage qualification | NOT_RUN | No receipt claimed |
| Original seven GWIN targets | BLOCKED_SOURCE_PROVENANCE before compilation | family003/gwin-original-scope-validation.json |
| Family003 target proofs | Zero target checks; missing dependency at first import | family003/external-first-source-probe.json |
| Scientific admission | false | All source and manifest boundaries |

The final 4-root closure contains **18,698 declarations**: type edges 161,216, value 287,278, structural 2,646, instance 124,680. Raw graph SHA-256: `924db5c92bb9be27a3ba8172b3db2a675b511c7de1fa39f8146713df92a34ced`. Dependency declarations are not new theorem counts.
 A stock compilation is distinguished from closure auditing, exported fresh-kernel replay, byte repeat, independent dependency reconstruction, alternate checking, and central admission. A failed subprocess is never counted as a mathematical negative control.

The unchanged central R2 probe generator, exact-type comparator, binder/universe checks, closure exporter, and source-origin audit were reused. A narrow orchestration script adapts these tools to the proposed new roots. It does not replace the production compact-stage driver or register new accepted units. A separate attempted six-root scope included the two original `gwin-decay` roots, their independent R2 expectation, and the original generated receiving consumer. Its legacy-fixture phase was interrupted before candidate compilation. Final checks therefore cover the four new roots separately; the original R2 fixture and consumer are not reported as freshly passed.

Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The project dependency allowlist consists of `FixedModulusDecay` and `ResidueClassPrimePower`. The closure audit rejects `sorryAx`, compiler trust escapes, the old window-selection route, terminal principal-weighted inputs, historical selected-prime calibration, and the other unchanged central forbidden dependencies. The exact manifest records the complete allowlist, denylist and required actual arithmetic origins.

The first exploratory run compiled the new candidate unchanged, matched all four literal statements, and obtained a four-channel closure of 18,698 declarations. It then ran the full-import `leanchecker --fresh --verbose R3Exact`; that subprocess exited `-9` after approximately 297 seconds with an empty diagnostic log. The cause was not independently established. The initial result JSON's default `NOT_RUN` field is corrected by an additive disposition record and the raw command receipt: the fresh check was executed and killed. A generated exporter source was also updated while that exploratory process was running; the original snapshot is preserved, and final fixed-source passes are separate. No exploratory receipt is relabelled as a clean final pass.

Relevant existing Python controls were exercised in normal and optimized modes: 13 R2 probe tests in each mode and 25 analytic tests in each mode. Repeated executions of the same suite by different workers are not extra unique tests or theorem proofs.


The narrowed fresh replay uses the pinned runtime's `leanexport` on the named receiving terms and `leanchecker --from-export` on the retained export. The pinned implementation replays exported declarations into an empty stock-kernel environment. Literal receiving types, source/binary hashes, raw export hashes and complete diagnostics are retained. This is a stock-kernel export replay, distinct from the failed full-import `--fresh` run. It is not an alternate checker or independent dependency reconstruction.

## 4. Runtime, dependency acquisition and outages

The compilation epoch is Lean 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The compiler binary SHA-256 is `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`.

A fresh check authenticated all 12,770 installed runtime members against the retained manifest from the official release archive. Archive SHA-256: `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`. Original archive-member manifest SHA-256: `6189149fcdc75936e1374af4d88b384b4ec1e69d8d17a9a53cfcd5f8fa259520`. There were zero mismatches. The evidence identifies the revalidation script and both pre-outage and recovered-runtime receipts. This is a manifest revalidation, not a fabricated canonical production-stage receipt.

For the narrow proof cone, 2,847 exact source-pinned cache archives were acquired. Extraction retained 37,011 artifact files, reusing 12,870 byte-identical existing files through read-only symlinks. Owned extracted bytes were 1,393,951,965. Archive identities and every retained object binding are recorded. The extraction utility is an acquisition mechanism, not a proof verifier. **Cache authentication is not an independent source rebuild.**

The executor became unavailable during the first extraction. `/workspace` evidence survived recovery; `/tmp` and `/home/agent` contents did not. The narrow cache was reacquired and runtime identity rechecked. The Family003 temporary source checkout was lost and was not represented as a surviving qualified build. No missing logs or object files were reconstructed from claimed outcomes. Storage readings initially documented approximately 78–127 MB available on the persistent workspace. Another workload then exhausted that shared capacity during the legacy R2-fixture check, preventing command/result receipts from being written. The empty receipts and process samples are preserved. The legacy fixture emitted a 17,232-byte object and a 2,319-byte information file, both retained with hashes, but its process exit was not recorded and is not invented. A 12 MB redundant owned inventory was removed only after exact comparison with its retained gzip copy, and final packaging moved to the temporary filesystem. No broad duplicate Family003 build was launched.

## 5. Exact APVK target and remaining mathematical chain

The existing target for a fixed positive modulus is

\[
\exists C>0\ \exists c>0\ \forall a\in(\mathbb Z/q\mathbb Z)^\times,
\quad\forall^{\infty}x\to+\infty,
\quad\left|\Psi_{q,a}(x)-\frac{x}{\varphi(q)}\right|
\le CxV_c(x).
\]

The constants precede the residue class; the target permits the eventual threshold to depend on it. The two actual consumers require this at `P.N₀*P.d` and `P.d`. Both moduli are positive, and the two applications may use different constants and thresholds. No assertion at modulus zero is needed.

**Published input, verified directly.** Koukoulopoulos, arXiv:1203.0596v3, Theorem 1.1, supplies a von Mangoldt progression estimate for reduced classes and `q≤(log x)^A`, with ineffective positive constants. Its actual proof is pretentious: sieve/exponential-sum input, rough-character estimates, higher truncated logarithmic derivatives, smoothing, unsmoothing and partial summation. The decisive quantitative dependencies include Lemmas 2.2–2.4, the Section 4 estimates, and (6.2). Thorner–Zaman, arXiv:2108.10878v2, Corollary 1.4 and Remark 1.5, instead use a prime-only logarithmic sum for `q≥2`, `x≥q^12`, retain the exceptional-zero secondary term, and give effective constants. Sources: [Koukoulopoulos](https://arxiv.org/pdf/1203.0596v3), [Thorner–Zaman](https://arxiv.org/pdf/2108.10878v2).

For a fixed `q>0`, choose `A=1` in the first theorem and take `x≥max(3,exp q)`. Then `q≤log x`; choosing constants before classes gives exactly the target quantifier order. A unit residue has a reduced natural representative, and for `x≥1` the positive integers up to `x` agree with `Icc 1 ⌊x⌋₊`. These are deductions connecting the published theorem to the existing interface, not Lean proofs of its analytic input.

For the prime-only alternative, retain the signed exceptional term

\[
-\frac{\chi_1(a)}{\beta_1\varphi(q)}x^{\beta_1},\qquad\beta_1<1.
\]

For a fixed modulus, its coefficient and exponent gap are fixed. The second strict-power error has exponent `1-c/log q<1`. Existing R2 absorption can remove these strict-power contributions. The new theorem removes the higher-prime-power correction. If a genuine prime-only estimate supplies `|Θ−x/φ(q)|≤C xV_c(x)`, the triangle inequality and the new correction give the actual target with `C+1,c`. This deduction identifies the exact remaining premise; it is not counted as another proved supplier.

| Component | Exact pinned input or present status |
|---|---|
| Progression character orthogonality | `ArithmeticFunction.vonMangoldt.residueClass_eq` is available; preserve the unit hypothesis. |
| Dirichlet-series/log-derivative identity | `LSeries_residueClass_eq` is available for the stated right half-plane; retain its sign. |
| Principal pole | Existing residue-class auxiliary identity and `LFunctionTrivChar_residue_one` are available. |
| Change of character level | `DirichletCharacter.LFunction_changeLevel` is available with its principal-pole exception. |
| Basic nonvanishing at/right of one | Available with the full principal-character exception; it does not supply a VK region. |
| Summatory/Dirichlet-series integration | `LSeries_eq_mul_integral` supplies an identity under its hypotheses, not a quantitative VK estimate. |
| Global prime-power bound | Existing Chebyshev theorems are available. |
| Actual classwise prime-power correction | Implemented and checked in this delivery. |
| Strict-power/log absorption | Existing R2 result, rechecked; no new arithmetic supplier. |
| Quantitative rough-character/higher-log-derivative estimate | Still unformalized in the inspected pinned source. |
| Prime-only VK estimate or full classical APVK | **OPEN_MATHEMATICS**. |
| `quadratic_primeError_selector_of_ap_vk` | Existing conditional receiver; its APVK premises remain. |

The precise source search was restricted to the pinned Mathlib number-theory tree and recorded in the source audit. Failure to find a matching theorem there is not a claim about all Lean developments. A full direct route should target the quantitative rough-character/log-derivative chain, rather than introduce another assumption equivalent to APVK. For a fixed modulus, finiteness of the real-character population may reduce the need for a uniform Siegel theorem, but the positivity/minimum argument and deep analytic estimate remain formal work; no effective algorithm is claimed.

Normalization must preserve the residual `(⌊x⌋₊−x)/φ(q)` when a finite character sum is centered by its integer cutoff. For an imprimitive character induced from `χ*`, the finite Euler product remains

\[
L(s,\chi)=L(s,\chi^*)\prod_{p\mid q}(1-\chi^*(p)p^{-s}).
\]

Its contribution to the **negative** logarithmic derivative is negative. Differentiation requires the corresponding nonzero factors and avoids poles/zeros. These identities must not be silently replaced by an equality between the imprimitive and primitive L-functions.

## 6. Original seven GWIN units: new reproducible blocker

The unchanged analytic qualifier's `scope('gwin-original')` actually exited 1 with `ValueError: fixture freeze differs`. The current hashes match the registry and old freezes are ancestors, but four fixtures have documented later parser/name/scope repairs. Requiring current bytes to equal the earlier freeze fails before the compiler starts. This is an authentication/provenance defect, not mathematical rejection.

| Original unit | Actual root under `Zeta23.Step4Compression.Analytic.GWIN` | Expected origin |
|---|---|---|
| GWIN.01 | `common_polar_moment_radius` | `Weighted.GWIN01` |
| GWIN.02 | `gamma_weight_normalization` | `AdditionalWeighted.GWIN02` |
| GWIN.03 | `gamma_signed_mean_uniform` | `GammaSuccessor.GammaSignedMean` |
| GWIN.04 | `gamma_lower_tail_subexp` | `GammaOriginal.LowerTail` |
| GWIN.05 | `gamma_upper_tail_subexp` | `GammaOriginal.UpperTail` |
| GWIN.06 | `exists_window_sub_mul_le_gamma` | `GammaSuccessor.GWIN06` |
| GWIN.07 | `gamma_second_scale_rebase_receiver` | `Rebase.GWIN07` |

Expected names have prefix `Step4PR333Expected.`. All seven have zero new target qualification in this run; GWIN.07 remains conditional. The full audit records source blobs, literal statements, and route rows.

The affected fixtures are `WeightedExpected.lean`, `GammaSuccessorExpected.lean`, `GammaOriginalExpected.lean`, and `RebaseExpected.lean`; `AdditionalWeightedExpected.lean` remains equal to its freeze. Exact original/current blobs, last repair commits and five delta patches are included. For `WeightedExpected`, the repair history includes `6b2e219f8984022e64e4c7126b36cc64a80ae158` followed by `46e3063f8931354e04540e227074ed683371cc70`; the proposal JSON records the latter as its last change. Central review should authenticate explicit successor transformations while preserving original freezes. No frozen statement or qualifier was rewritten here.

The original Gamma obligations keep `k=Nat.ceil(t²/9)`, `Z=k!/3^(k+1)`, and signed normalization `3*t*(1+X)*(3/R)^k`. The absolute value remains outside the signed integral. Tail estimates retain the negative contribution of `H−exp(−t)`. The separate M51 `[T,C*T]` selection uses a parameter-dependent constant and linear-order moments; it does not discharge these quadratic-order obligations or prove selection at the deterministic `24*T`. Centering retains opposite signed samples and absorbs the factor two only after obtaining the absolute bound. Historical M51 stock receipts were not relabelled as new checks.

## 7. Family003: authenticated source, zero target qualification

The source-only qualifier ran afresh and authenticated **2,943 modules**: 2,924 OAI, four PrimeNumberTheoremAnd, and 15 RellichKondrachov. Original upstream commit is `231fff3d84657fd4e36282e32c099d048bbe6b68`; original epoch Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The retained upstream manifest SHA-256 is `3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b`, exactly matching the historical source identity. This is fresh source authentication, not a fresh theorem proof.

The exact external target retains the principal-character exception:

```lean
∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
  (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
    DirichletCharacter.LFunction χ s ≠ 0
```

The six unique targets are the external `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`, the actual receiver `primeError_power_tail_of_seven_eighths`, and `Step4Family003.linear_selector`, `.quadratic_selector`, `.closed_populations`, and `.restricted_populations`. The receiver-only scope repeats the second target and is not a seventh independent root.

A fresh first-source import probe failed because `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum.olean` was missing. No target theorem was reached. The header census found 3,863 Mathlib modules in the external cone, 3,152 missing objects; its GaussSum subcone had 2,635 modules and 1,924 missing objects. These counts describe the cache at that probe, not the later narrow arithmetic cache, and are not a declaration-level proof graph. All source files in the surveyed cones were present.

The unchanged alternate preflight exited 1 with `bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted`. There was no pass marker. Neither a sandbox bypass nor a substitute alternate target check was attempted.

The two authenticated compatibility byte transformations were audited with exact pre/post hashes. The committed manifest prescribes Rellich's original patched tree `bfcc493ea4ec5071682badfba06ea30c0f40c2eb` and effective tree `a780227cda98b7cd9fd3cde2ae50677014700aab`; the fresh audit verified the exact module transformation, not a reconstruction of that whole effective tree. CountByIntegralChi's exact module postimage is retained separately. Wrong Rellich preimages produced the intended rejection. These byte checks are not source-body compilation. The original manifest and source pins were preserved. Current-head Family003 CI remained queued with no compiler steps returned; no hosted pass is inferred. A final targeted check also found GaussSum.olean absent from both the surviving baseline cache and the newly acquired narrow arithmetic cache; this was object-presence inspection, not a new compiler run.

## 8. Peer handoff and receiving ranges

The actual contour route uses `43/48` and a `5/48` tail. The deterministic clock has margin `24*(5/48)−2=1/2`. For `T≥24`, the linear clock `24*T` lies in `[T,T²]`. For the quadratic rebase, set `T'=T²/24`; then `T'≥T`, `A≤exp(T)≤exp(T')`, and `exp(−T')≤exp(−T)`. The original coefficient remains fixed in its original order.

The closed signed-character formula remains restricted to `M=18480`, `AllowedPrime d`, and `x≥1`. It retains logarithmic-derivative centering, the normalized vertical integral at `1/16`, the signed occurrence series, summability, and every residual. The sign of `rho*(rho−1)` is preserved. No unproved extension of `SevenEighthsNonvanishing` is supplied.

| Conditional analytic input | S1 receiving range | S2 receiving range |
|---|---|---|
| Shifted `43/48` line and `5/48` tail | `κ≥19/16` | `43/48<β<1` |
| Closed eighth estimate | `κ≥9/8` | `7/8<β<1` |

The S2 lower bounds remain strict to absorb fixed amplitudes. Equality needs its actual additional premises. Neither the new correction nor classical APVK proves the full small-tolerance S1/S2 supplier.

For R3-05/06/07, the useful delivered facts are the exact correction theorem, the unchanged conditional selector interfaces, precise range restrictions, and reproducible qualification blockers. There is no new accepted external nonvanishing or contour receipt to consume as unconditional input.

## 9. Smallest remaining tasks and central integration

1. Select one canonical prime-power implementation and reconcile proposed IDs by immutable head and fully qualified name. Do not import both as separate supplier advances or transfer fixtures across reversed conjunction order without an explicit bridge.
2. Reproduce the selected implementation's source-bound checks in the approved composed stage, including the independent dependency and actual alternate gates. Local partial phases do not grant admission.
3. Authenticate the four known original-fixture successors without erasing original freeze history, then rerun the seven original literal expectations.
4. Provision the complete pinned Family003 dependency cone and a functioning alternate preflight; compile the exact external theorem and all six unique targets. Retain the full principal exception and authenticated compatibility overlays.
5. Formalize the missing quantitative rough-character/log-derivative chain or the genuine prime-only progression estimate. Combine that established arithmetic input with the new correction and existing decay lemmas, then instantiate the two actual moduli and requalify the exact selector receiver.

The manifest supplies pre/post identities, literal expectations, origin restrictions, phase receipts, resource failures and complete ownership. The evidence archive retains raw successful and failed logs, generated consumers, closures, runtime/cache inventories, fixture deltas, concurrent comparison, and the exact local source history. The delivery receipt records actual destination metadata and checksums; it is not a proof-admission receipt.
-\frac{\chi_1(a)}{\beta_1\varphi(q)}x^{\beta_1},\qquad\beta_1<1.
-\frac{\chi_1(a)}{\beta_1\varphi(q)}x^{\beta_1},\qquad 0<\beta_1<1.
