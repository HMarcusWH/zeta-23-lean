# R3 GWIN handback — 10 December 2026

## Result

**Three new arithmetic lemmas have passed fresh Lean compilation, exact-type/binder/universe checks, permitted-axiom checks and a complete four-channel dependency audit.** They establish the actual arithmetic-progression prime-power correction and its absorption into the precise Vinogradov–Korobov (VK) error envelope. The two existing Round 2 decay roots also passed fresh narrow checks. The full arithmetic `FixedModulusAPVK` supplier remains open.

The seven original Gamma roots, actual M51 roots and centering have no new proof-qualification claim. The original Gamma qualifier reproducibly fails its historical fixture binding before reaching a target proof. Family003 has a fresh successful authentication of all 2,943 source modules and the authorized compatibility transformations; complete dependency acquisition, target compilation and independent/alternate proof checking remain blocked or unexecuted.

This handback satisfies the assignment's partial-result route: actual formalized missing arithmetic content, exact remaining mathematical obligations, source-bound evidence and explicit blocked phases. It does not claim full analytic qualification or scientific admission.

`proof_acceptance = false`  
`independent_supplier_admitted = false`  
`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN`

## 1. Source identity and isolation

| Identity | Value |
|---|---|
| Repository | `HMarcusWH/zeta-23-lean` |
| Assigned immutable base | `9f62bf89b4e86adcdfea155c2322859bed000bdd` |
| Assigned tree | `5065d9c3573765299fa37fc03ae72edc8f6b9a4d` |
| Local independent fixture freeze | `a2e7b4014ce77954071eeb564199c851e6e34153` |
| Local checked source commit | `7e376f7e334b10fb12cf159e96b9a23bd8af9fb6` |
| Published source commit | `bd979d45d5fa19747ee43ecaf3194d845619a4f5` |
| Exact tree shared by checked and published source | `006302af3e7aded1f94a087426901db7e50f1c42` |
| Isolated branch | `research/step4-r3-gwin-20261210` |
| Observed PR333 head | `832323de1f765f7a8f703ef5ff3e74a9a7a162e9` |
| Observed main | `f6471f0e2027e2aaaca1315e0768826ee01e5840` |

[Published source](https://github.com/HMarcusWH/zeta-23-lean/commit/bd979d45d5fa19747ee43ecaf3194d845619a4f5) is a later publication of the exact checked tree. It is not the local compilation commit, and its timestamp does not represent the original independent fixture freeze. The evidence includes a verified Git bundle of the two local commits, with the assigned base as prerequisite, preserving that chronology.

The branch was created through the GitHub connector after a direct Git push failed for unavailable command-line credentials. Remote readback confirms the branch, publication commit, exact tree and unchanged PR333/main identities. No PR was opened, no merge was performed and no workflow was dispatched. The 75-file workflow inventory found no push trigger matching this isolated branch. Existing hosted paper/analytic jobs were inspected; their queued states were not treated as proof results.

Exactly four additive paths form the patch:

- `Zeta23/Step4Compression/Analytic/GWIN/PrimePowerProgressions.lean`
- `verification/step4-pr333/r3-gwin-20261210/PrimePowerExpected.lean`
- `verification/step4-pr333/r3-gwin-20261210/fixture_provenance.json`
- `verification/step4-pr333/r3-gwin-20261210/PROPOSED_SUPPLEMENTAL_ROOTS.json`

The original registry, its 186-unit denominator, the seven original GWIN dispositions, protected products, source seals and admission flags are unchanged. The three new identifiers are supplemental proposals. The fixture provenance file deliberately preserves its pre-compilation `NOT_COMPILED` state; current execution results reside in this handback and its evidence.

## 2. New mathematical content

For exactly the repository's natural-number interval `Finset.Icc 1 ⌊x⌋₊`, define

\[
\psi_{q,a}(x)=\sum_{1\le n\le\lfloor x\rfloor}
 [n=a\pmod q]\Lambda(n),
\qquad
\theta_{q,a}(x)=\sum_{1\le n\le\lfloor x\rfloor}
 [n=a\pmod q][n\text{ prime}]\log n.
\]

The definitions use `a : ZMod q` and the literal equality `(n : ZMod q) = a`. No prime-power term, endpoint or sign is silently changed.

### R3-08.01 — Exact difference

`progression_primePower_gap_eq` proves, for every natural `q`, every class `a` and every real `x`,

\[
\psi_{q,a}(x)-\theta_{q,a}(x)
=\sum_{1\le n\le\lfloor x\rfloor}
 [n=a\pmod q][n\text{ not prime}]\Lambda(n).
\]

The proof cancels prime summands using the actual von Mangoldt value at a prime. Nonprime summands retain their original nonnegative weights. It has no PNT or zero-free-region premise.

### R3-08.02 — Explicit uniform bound

`progression_primePower_gap_bounds` proves, for every `q`, every `a` and `x ≥ 1`,

\[
0\le \psi_{q,a}(x)-\theta_{q,a}(x)
\le 2\sqrt{x}\log x.
\]

The residue-class sum is bounded by the unrestricted nonprime von Mangoldt sum. The proof identifies the natural-number intervals `Icc 1 floor(x)` and `Ioc 0 floor(x)` exactly, then consumes pinned Mathlib's `Chebyshev.psi_sub_theta_le`. The constant does not depend on the modulus or class. Neither positivity of `q` nor the reduced-class condition is needed for this correction; even `q = 0` is permitted by its formal type.

The domain `x ≥ 1` is substantive. At `0 < x < 1` the finite sum is empty while `2 sqrt(x) log(x)` is negative. The proposed weakening to `x > 0` was rejected by an actual negative control.

### R3-08.03 — Absorption into the exact VK envelope

Let

\[
V_c(x)=\exp\left(-c\frac{(\log x)^{3/5}}
 {(\log\log x)^{1/5}}\right).
\]

`progression_primePower_gap_vk` proves

\[
\forall c>0,\quad
\forall^{\infty}x,\quad
\forall q\;\forall a:\mathbb Z/q\mathbb Z,
\quad |\psi_{q,a}(x)-\theta_{q,a}(x)|\le xV_c(x).
\]

The eventual threshold is selected before all moduli and classes. The proof reuses the already integrated `fixed_power_log_absorption` with coefficient 2, exponent 1/2 and logarithmic exponent 1. Its positivity and strict power-saving hypotheses remain intact. This is a new application to actual arithmetic sums, not a second claimed proof of the existing general absorption theorem.

The candidate compiled without a proof-body repair. The single harmless linter suggestion in its first successful log was retained rather than changing already checked source bytes. An independent reviewer checked the signs, interval, domain, quantifier order and required arithmetic inputs.

## 3. Exact remaining APVK obligation

The actual target still asks, for each fixed positive modulus, for positive constants selected before all reduced classes:

\[
\exists C>0\;\exists c>0\;\forall a,
\quad \operatorname{IsUnit}(a)\Longrightarrow
\quad \forall^{\infty}x,
\quad \left|\psi_{q,a}(x)-\frac{x}{\varphi(q)}\right|
\le CxV_c(x).
\]

The source audit reopens `FixedModulusAPVK` and its actual receiver. The two required instances are `P.N₀ * P.d` and `P.d`. The source's primality of `P.d` and nonzero `P.N₀` ensure positivity and, for the alternative prime-only route, both moduli are at least two. Their analytic constants may differ. The coefficient `A`, source scale and receiving quantifiers remain those of the existing selector.

Here is the precise reduction now available. If a future proof supplies the prime-only estimate with common constants `C,c > 0`, then

\[
\begin{aligned}
\left|\psi_{q,a}(x)-x/\varphi(q)\right|
&\le \left|\theta_{q,a}(x)-x/\varphi(q)\right|
   +|\psi_{q,a}(x)-\theta_{q,a}(x)|\\
&\le (C+1)xV_c(x)
\end{aligned}
\]

eventually. Thus the exact target receives constants **`C+1,c`**. This reduction is documented mathematical reasoning; no extra conditional Lean wrapper was added or counted as a discharged supplier. The missing prime-only distribution estimate is still an explicit premise.

The primary-paper review checked Koukoulopoulos, arXiv:1203.0596v3, Theorem 1.1 and its actual pretentious proof, and Thorner–Zaman, arXiv:2108.10878v2, Corollary 1.4 and Remark 1.5. The detailed dependency map is in `literature/APVK_literature_and_formal_gap_audit.md` within the evidence. It distinguishes available character orthogonality, L-series identities, continuation, principal pole, imprimitive factors, Abel summation and nonvanishing APIs from the missing quantitative estimates. Source searches and authenticated pinned APIs support that map; no claim of an exhaustive theorem-name impossibility is made.

For fixed positive `q`, setting the published range parameter to 1 and taking `x ≥ exp(q)` gives `q ≤ log x`. This permits the required constants before the class and the eventual threshold. The exact finite-sum conversion retains von Mangoldt weights. Ineffective existential constants are compatible with the target. For the prime-only alternative, the explicit exceptional term has negative character sign and fixed exponent strictly below one; the R2 absorption theorem applies only with that strict inequality. The new prime-power correction removes one separate arithmetic step in that alternative.

The first deep missing component in the inspected classical chain is the shifted exponential-sum estimate. The precise sieve input, rough character-sum bounds, all-order logarithmic-derivative estimate and quantitative smoothing/unsmoothing chain also need formalization or mathematically equivalent replacements. Mere nonvanishing on `Re(s) ≥ 1` supplies no VK rate. No new axiom, arbitrary error-function hypothesis or imported unsupported supplier was used to conceal those obligations.

Primary sources: [Koukoulopoulos v3](https://arxiv.org/pdf/1203.0596v3), [Thorner–Zaman v2](https://arxiv.org/pdf/2108.10878v2), and [pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Exact project target: [FixedConductorClasses](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23/Step4Compression/Analytic/GWIN/FixedConductorClasses.lean).

## 4. Fresh verification and its limits

The execution used Lean 4.35.0 at compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The compiler executable SHA-256 is `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`. The archived runtime was freshly checked against 12,770 recorded members. The narrow cache acquisition and recovery receipts identify 2,847 downloaded artifacts. These cached dependencies were not independently rebuilt.

The independent new fixture was authored by a separate reviewer from the mathematical contracts before the candidate existed. It expands every finite sum and imports no candidate module. It was committed before candidate implementation and compiled before the candidate in the successful staged sequence. Its SHA-256 is `a5beeb465376873c84828ad7aa46109b6b0d6289a30b73409f313cb9b4bcc7c7`.

That pre-candidate freeze applies to the three new R3 roots. The original R2 decay expectation retains its separate retrospective provenance: it was authored after the original candidate source but before its original compilation. This attempt used that literal R2 expectation unchanged and does not upgrade its historical authorship status.

Fresh consumers use the unchanged central exact-type and binder checks. They require the correct named roots, rigid universe arity and binder signatures, then inspect each root's actual axiom report. All five roots report only `propext`, `Classical.choice` and `Quot.sound`.

| Phase | Existing R2 decay roots | Three new arithmetic roots |
|---|---|---|
| Fresh fixture compilation | PASS | PASS |
| Fresh candidate compilation | PASS | PASS |
| Exact named types, universe arity and binders | PASS, 2 roots | PASS, 3 roots |
| Permitted-axiom audit | PASS | PASS |
| Complete four-channel closure | PASS | PASS |
| Fresh project-output repeat | Incomplete; timeout and sidecar differences | Incomplete; timeout and sidecar differences |
| Full central compact-stage qualification | Not claimed | Not claimed |
| Independent dependency reconstruction | Not run | Not run |
| Alternate target checker | Not run; sandbox preflight failed | Not run; sandbox preflight failed |
| Scientific admission | False | False |

The combined graph contains **18,698 distinct declarations**, shared across five roots. Per-root reachability counts are 17,211 for strict-power absorption, 16,660 for the linear-error obstruction, 16,707 for the exact progression difference, 18,306 for its explicit bound and 18,695 for its VK absorption. These are dependency counts, not new theorem counts or five disjoint populations.

The unchanged graph auditor checked 161,191 type references, 287,350 value references, 2,646 structural references and 124,674 instance references. It found no open edges, forbidden declarations, unexpected axioms or unregistered project origins. The only allowed project modules are the existing `FixedModulusDecay` and new `PrimePowerProgressions`. The required actual inputs include prime von Mangoldt evaluation, von Mangoldt nonnegativity, the Chebyshev bound and the R2 absorption theorem.

Graph SHA-256: `389f0d20b3f66769dbad22d007a0888cc5eb61976577f08c96df8f46698afab6`.

Seven controls passed their intended classifications: one positive consumer and six deliberately invalid consumers. The negatives test a wrong proposition, extra hypothesis, implicit binder, universe arity, reversed prime-power sign and weakened domain. The logs show the expected type/binder/universe diagnostics. A missing dependency or unrelated process failure is never accepted as a successful negative control.

The fresh second project stage compiled both independent fixtures first, then both candidate modules. The completed modules produced 20 comparable object files; 18 matched their first-run bytes. All four main `.olean` files matched. The new candidate's `.olean.private` and `.olean.server` sidecars differed; the cause is unresolved and is a separate obstacle to a full byte-repeat claim. The next R2 exact consumer exceeded its recorded 120-second execution limit (exit 124). The second new-root consumer and second graph export were not reached. Accordingly the full project-output/graph repeat remains **incomplete**, with both the observed sidecar differences and the consumer timeout retained, even though candidate compilation succeeded again. The earlier completed first-run exact-type and graph receipts remain separate evidence. An earlier manual interruption between fixture and candidate compilation is retained, and the subsequent bounded continuation is recorded explicitly. No independent dependency reconstruction is inferred from this cached-dependency repeat.

Earlier failed attempts are preserved. They include a missing-object import, a process terminated with code -9 whose cause was not established, and two explicit Lean memory-limit exceptions. Later successful receipts supersede those attempts only for the narrow scopes actually rerun. An executor outage removed temporary stages; retained logs and manifests survived. The narrow cache was subsequently restored. None of these environmental failures is represented as a proof of a false proposition.

## 5. Original Gamma, actual M51 and centering

The unchanged original-scope qualifier was executed against `gwin-original` and exited with `ValueError: fixture freeze differs` before proof checking. Every current fixture hash matches the current scope record, but four of five historical freezes do not match their current bytes:

| Fixture | Recorded historical blob | Current reviewed blob | Observed difference |
|---|---|---|---|
| `WeightedExpected.lean` | `9403843394759933cd49683640ab81617c259c76` | `e734402c1d91a78a59154b7e8b0c5ef22ad2b414` | Namespace opening and qualified unrelated S2 name |
| `GammaSuccessorExpected.lean` | `6ada124de4f8f16c372fa16c7c52cdd7ae3fa591` | `79d73cab66d5a5f34c3f4d8d7c5da3a50a8bb12c` | Parser spacing |
| `GammaOriginalExpected.lean` | `c3a4c74d3a3e850a403eeb3261959876cced1fc3` | `44165bfc7081831e41dfa419f6c16939034a2597` | Parser spacing |
| `RebaseExpected.lean` | `d9bc40a769ca1585dee70c76db52e2efa3f4f3a5` | `b0fb0603c4dbc803f74b70a0e0f0a3ee349935b8` | Scoped Finset opening |

`AdditionalWeightedExpected.lean` is unchanged. The evidence includes original and current bytes, ancestry checks, the literal deltas and the failing command/log. The required correction is an explicit authenticated binding of the already reviewed postimages while preserving original statements. Nulling the freeze, silently accepting current bytes or weakening the comparator would remove a required gate; none was done.

The source audit preserves these separate mathematical obligations:

| Original unit | Preserved contract and current disposition |
|---|---|
| GWIN.01 | One common `3 < R < 4` and eventual threshold before all moments and coefficients; no fresh target check |
| GWIN.02 | `Z = k! / 3^(k+1)`, positive and normalized on `Ioi 0`, including `k = 0`; no fresh target check |
| GWIN.03 | Signed integral with factor 3 and the separate eventual estimate at `ceil(t²/9)`; no fresh target check |
| GWIN.04 | Actual lower-tail negative loss `max(0, exp(-t)-H)`, retaining its domain; no fresh target check |
| GWIN.05 | Actual upper-tail negative loss with the original quadratic cutoff; no fresh target check |
| GWIN.06 | Actual same-pair signed selector on `[t,t²]`, coefficient quantified in its original order; no fresh target check |
| GWIN.07 | Actual `RelaxedAtScale` second-scale receiver with its source and rebase premises; no fresh target check |

The actual GWIN.06 proof route uses tilted tail compensators with coefficients 6 and 1; the source audit does not falsely identify this as direct consumption of both registered original-tail statements. All seven original dispositions remain unchanged.

Actual M51 roots `m51_fixed_polar_moments`, `m51_linear_window_of_polar` and `m51_original_signed_window` remain separate from the six generic M51 core roots. A moment order `ceil(K*T)` and a parameter-dependent interval constant do not establish deterministic `24T` or the original quadratic schedule.

Opposite-sample centering retains the direction of both one-sided hypotheses: `w ≤ ε`, `-z ≤ ε`, `|w-v| ≤ δ` and `|z-v| ≤ δ` imply `|v| ≤ ε+δ`. The actual diagonal construction uses samples at coefficients 0 and 2. This was source-audited, not freshly qualified by the prime-power controls.

Detailed evidence: `gamma/GAMMA_AUDIT.md`, `gamma/source-audit/source-audit.json`, `gamma/source-audit/fixture_freeze_deltas.patch`, and `gamma/original-scope.*`.

## 6. Family003: authenticated source, blocked proof phase

The unchanged source-only qualifier completed with exit 0 and status `PASS_SOURCE_REHEARSAL_ONLY`. It authenticated **2,943 modules: 2,924 OAI, 4 PNT and 15 Rellich**. The resulting 572,727-byte upstream manifest is byte-identical to the frozen original, SHA-256 `3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b`.

The original upstream commit remains `231fff3d84657fd4e36282e32c099d048bbe6b68`, tree `a5b0bb52896770a26d9f7f02c1e5f78238a4aff7`. Its original Lean 4.34.1 epoch is recorded separately from the compact replay epoch. The pinned PNT/Rellich histories and patched trees were authenticated. The authorized CountByIntegralChi transformation was checked on a copied authenticated preimage saved with its postimage in the evidence. Rellich was reconstructed as a complete disposable dependency tree, with only the three authorized `hs.nullMeasurableSet` call changes. The full compact receiver stage and its effective-source receipt were not prepared. The original upstream manifest was preserved.

The external root's full statement retains

```lean
{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
(hs : (7 / 8 : ℝ) < s.re)
(hpole : ¬ (χ = 1 ∧ s = 1))
```

before asserting `DirichletCharacter.LFunction χ s ≠ 0`. The principal-character exception is not removed.

An actual dependency compilation stopped with the missing pinned object `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum.olean`. It produced no accepted target object and did not reach the external nonvanishing theorem body. The recorded source-header census found 3,863 Mathlib modules in the external source cone, with 3,172 objects missing from the inspected inherited cache; the GaussSum cone had 2,635 modules and 1,944 missing objects at that snapshot. These are acquisition diagnostics, not a kernel dependency graph or a timeless cache claim.

The storage budget and environment receipts explain why a duplicate broad acquisition/rebuild was not started. The temporary source stage was lost during executor recovery; its raw successful source authentication and transformation evidence survives. The later narrow prime-power cache does not constitute a complete Family003 dependency reconstruction.

The unchanged alternate preflight's documented `--probe-only` sandbox arm exited with:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

No alternate target checker, positive checker probe or forbidden-axiom checker probe ran. No success marker was fabricated and the sandbox requirement was not bypassed. The source/control code itself passed 66 Python test executions: normal and optimized runs of the eight Family003 and 25 analytic tests.

There are **six distinct relevant target roots**, all unexecuted in this attempt: the external nonvanishing theorem, `primeError_power_tail_of_seven_eighths`, and the four composed linear selector, quadratic selector, closed-population and restricted-population roots. The receiver-only scope overlaps the power-tail root; it does not add a seventh distinct theorem.

Detailed evidence: `family003/FAMILY003_AUDIT.md`, `family003/FAMILY003_STATUS.json`, source rehearsal, overlay/tree authentication, dependency import failure, storage census and the sandbox preflight logs.

## 7. Receiver boundaries and cross-lane handoff

These are source-bound handoff facts, not newly accepted contour receipts:

- Preserve the shifted line `43/48` and tail exponent `5/48`. The linear-window margin is exactly `24*(5/48)-2 = 1/2`.
- Distinguish the deterministic `24T` selector from the rebase `T²/24`. The latter requires sufficiently large `T`, in particular `T ≥ 24`, while retaining the same arithmetic pair and coefficient.
- Preserve the centered explicit-formula scope `M = 18480`, allowed prime `d` and `x ≥ 1`, including the signed Gamma centering, the `1/16` integral normalization and all residues/residuals.
- Preserve the receiving S1 closed endpoints `κ ≥ 19/16` or `κ ≥ 9/8`, according to the actual supplied premise.
- Preserve the S2 open ranges `43/48 < β < 1` or `7/8 < β < 1`, according to the actual supplied premise. Boundary equality cannot be inferred.
- A fixed-modulus classical VK supplier would advance the existing quadratic selector. It does not by itself prove full small-tolerance S1/S2, a general-modulus centered formula or global RH.

For R3-05/06/07, the deliverable now available is the exact progression prime-power correction and its fresh evidence. No new accepted contour or Family003 selector receipt exists to hand onward. The proposed roots may be consumed only within their stated domain and their current qualification status.

## 8. Concrete remaining work

1. **Classical arithmetic supplier:** Formalize the missing quantitative character/analytic chain or a complete alternative prime-only VK theorem, then instantiate the two exact moduli. Reuse the new correction and existing R2 absorption rather than adding further assumed-bound wrappers.
2. **Original Gamma provenance:** Authentically transport the four existing reviewed fixture postimages from their original freeze history, preserve the literal contracts, then rerun the seven original roots and their real dependency graph.
3. **M51 and centering:** Run the actual polar and centering targets, with their own exact fixtures and signs; generic scalar support is insufficient for those scopes.
4. **Family003 proof qualification:** On an adequately provisioned authorized runner, reconstruct the complete pinned dependencies, restore only the authenticated source overlays, and compile the six actual roots. Follow with exact-type, axiom, closure and fresh-repeat phases.
5. **Independent acceptance gates:** Reconstruct dependencies independently and execute the unchanged sandboxed alternate checker with intended rejection controls. Central scope registration, review and admission remain separate decisions after those results exist.

The checked new code is ready for source review as an isolated additive ingredient. No original unit has been promoted, and no mathematical premise has been converted into an accepted supplier by this handback.

## 9. Delivery and reproducibility

The delivery contains this handback, the exact four-path patch, a machine-readable manifest, and an evidence ZIP with per-member sizes/SHA-256 identities. The archive includes raw successful and failed command logs, the independently frozen fixture, actual candidate source, exact consumers and controls, four-channel graph exports, object inventories, publication readbacks, upstream authentication, specialist reviews and the local Git history bundle.

The patch is verified against the assigned base in a separate Git index, and its resulting tree must equal `006302af3e7aded1f94a087426901db7e50f1c42`. The ZIP is checked for CRC/readability and member hashes before delivery. Remote parent, size and checksum readbacks are recorded separately in `R3_GWIN_delivery_receipt.json`, avoiding a self-referential manifest hash.

Requested destination: [arithmetic audit folder](https://drive.google.com/drive/folders/1sF66eM15qDermQzDx2ShGodTjz24G0E5).
