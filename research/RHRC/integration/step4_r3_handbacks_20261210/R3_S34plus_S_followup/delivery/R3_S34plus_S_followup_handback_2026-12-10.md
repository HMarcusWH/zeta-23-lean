# R3-05 follow-up — the balanced second-scale premise reduced

**Research handback — 10 December 2026**  
**Outcome: a new uniform one-sided second-scale estimate; both independent suppliers remain OPEN.**  
**Formal status: two analytic roots compiled and stock-exact checked; five arithmetic adapters uncompiled. Full qualification is incomplete.**  
**RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN.**

## 1. Main result and its exact scope

The existing conditional absolute tail with exponent 5/48 is sufficient for the literal balanced receiver at the second scale. It does not need to be strengthened or renamed as an eighth-power tail. The new estimate uses the original scale t(x)=10^6 log x and works for every u above that left endpoint, hence throughout the complete original interval.

Only the one-sided lower tail is needed. If alpha>=0, D>=0, and eventually -R(y)<=D y^(-alpha), then

\[
10^6\alpha\ge\tfrac12-s
\quad\Longrightarrow\quad
\forall^\infty x\ \forall u\ge10^6\log x,
\quad -R(e^u)\le D x^{-1/2+s}.
\tag{A}
\]

The threshold is fixed before x and u. The amplitude D is unchanged. Equality in the exponent margin is allowed. In particular alpha=1/2,000,000 suffices for every positive tolerance s. The actual source's conditional exponent 5/48 gives 10^6 alpha=312500/3, leaving ample second-scale margin.

This reduces the analytic premise of the zero-coefficient balanced construction. It does not supply the actual first-scale rich population at arbitrarily small tolerances, prove Family003, or supply an affordable physical index. The permitted research-result branch is fulfilled by the new estimate and its explicit actual-source adapters; neither S34S.08 supplier is claimed closed.

The two analytic proof bodies compiled unchanged and passed the existing rigid exact-type, universe/binder and allowed-axiom checks. Four actual balanced adapters and one physical-price receiver are delivered as uncompiled candidates. Complete dependency closure, fresh kernel replay, repeated objects, independent rebuilding and the alternate checker remain incomplete or unrun. These limits are part of the result, not omitted gates.

## 2. Source identity and isolated change

| Item | Exact identity |
|---|---|
| Original assignment base | `9f62bf89b4e86adcdfea155c2322859bed000bdd` |
| Prior R3 handback / follow-up parent | `a000f1c1bb401191f9cbc6fa5ba663da17d321f8` |
| Final isolated local head | `476ac302473721017dcd8cc51073f5a96916b9ac` |
| Final tree | `c977f474ac8cb27aa16a1ed056c837fc70000aa8` |
| Fixture freeze | `5910f2e5eb32977a90f491ced3a844f4c4701f43` |
| First candidate source commit | `cda8ba461c055bd62d8b06ead0b307f1fa9a1cd1` |
| New delta | 17 added paths; zero existing paths modified or deleted |
| Prior R3 source | All 15 prior added paths preserved byte-for-byte |
| Observed live PR head | `3dc7023b9ba36c191204914470ff7b6e2a8484ba` |
| Publication | Local branch only; portable patch and history bundle delivered |

The patch is the follow-up delta from the prior R3 head. Clean-index application there reproduces the final tree exactly. It also applies on the original assignment base; that produces the follow-up-only tree recorded in the manifest, rather than a tree containing the earlier 15 additions. The portable bundle includes the full local lineage and requires the original assignment base.

The live PR remains open, draft and unmerged, with main observed at f6471f0e2027e2aaaca1315e0768826ee01e5840. Its nine changed paths since the original base are disjoint from this follow-up. The newer commit object was not available locally, so this is a source-overlap comparison, not a claimed clean-index replay on that live head. The observed R2 composition run 48449061624 was queued; no hosted proof pass is inferred. No remote branch, PR, main or CI mutation was performed.

## 3. Exact residual, sign and quantifier order

The original residual is

\[
\begin{aligned}
&0<s,\quad0<C,\quad x\ge2,\\
&\exists A_x\in[0,e^{t(x)}]\ \forall u\in[t(x),t(x)^2],\\
&R_{d,18480}(x)-R_{d,18480}(e^u)+A_xR_{d,1}(e^u)
\le Cx^{-1/2+s},\qquad t(x)=10^6\log x.
\end{aligned}
\]

The coefficient is selected before every u. The new construction chooses A_x=0. This admissible choice is made without observing u, and the same prime d still appears in the two original error functions. It leaves the second-scale term -R_{d,18480}(e^u). Therefore only a lower bound for R_{d,18480} is required; there is no modulus-one tail premise.

Assume the lower tail holds from y>=Y0 with Y0>=1. Choose X>=max(2,Y0^(1/10^6)). For x>=X and u>=10^6 log x, e^u>=x^(10^6)>=Y0. Since alpha>=0,

\[
-R(e^u)\le D e^{-\alpha u}
\le D x^{-10^6\alpha}
\le D x^{-1/2+s}.
\]

The Lean proof implements this argument with eventual thresholds and exponent monotonicity. It controls all u above the original left endpoint, which is stronger than restriction to the original bounded interval. It does not substitute a favorable selector at one time for the required universal interval.

Now take one actual prime with a complete cofinal first-scale window estimate and a fixed amplitude C_d. Combine that estimate with (A), using the fixed lower-tail amplitude D_d. Asking for the original complete window beyond the fixed threshold X yields the literal balanced residual with fixed amplitude C_d+D_d. This amplitude is chosen before the horizon, the window, x and u. Both endpoints [Y,Y^(3/2)] are retained.

When the existing clipped-grid result is the first-scale input, its previously established amplitude increment is simply retained: C_grid+1/3840+D_d. The interpolation theorem is reused unchanged and is not reconstructed or counted as a follow-up theorem.

## 4. How much tail is actually required?

For fixed 0<s<1/2, the critical pure-power exponent for this uniform zero-coefficient second-scale-error bound is

\[
\alpha_s=(1/2-s)/10^6.
\]

This criterion is exact within that construction. Necessity follows by evaluating the uniform bound at the included endpoint u=t(x), then rescaling y=x^(10^6). Once t(x)>=1, this endpoint belongs to the literal interval. The result is the corresponding eventual lower-tail estimate -R(y)<=D y^(-alpha_s).

Consequently 1/2,000,000 is the sharp exponent among single fixed pure-power lower bounds that guarantee the conversion for every s>0. This is not a globally weakest functional condition. For example, a fixed logarithmic loss at that critical rate can be absorbed separately using each positive tolerance. It is also not a necessity statement for a general balanced construction with nonzero A_x, where actual correlation between the two errors could matter.

A subpower or stretched-exponential envelope must be treated separately. At the left endpoint, an envelope exp[-c(log y)^beta], 0<beta<1, has ratio to x^(-1/2+s)

\[
\exp\{(1/2-s)\log x-c(10^6)^\beta(\log x)^\beta\}\longrightarrow\infty
\quad(0<s<1/2).
\]

Thus that envelope alone does not establish this uniform zero-coefficient bound. This is an implication test on the envelope, not a counterexample for the actual primeError or the unrestricted balanced target. A favorable quadratic selector u=T^2 does not remove u=T from the original universal interval. The classical APVK subpower route and the conditional Family003 power-tail route remain distinct.

## 5. Consuming the actual 5/48 source

The retained declaration `primeError_power_tail_of_seven_eighths` supplies the actual `FixedPowerTail (5/48)` only under its explicit `SevenEighthsNonvanishing` premise and the original prime/modulus conditions. The premise is exactly

```lean
∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ},
  (7 / 8 : ℝ) < z.re →
  ¬ (χ = 1 ∧ z = 1) → χ.LFunction z ≠ 0
```

The same implicit binders and principal-character exception are expanded in the frozen fixture and manifest. It quantifies over all moduli. It is not discharged by this follow-up.

The actual adapter uses -R<=|R| and keeps the 5/48 exponent unchanged. The resulting conditional equivalence identifies `balancedGood s d` with the original complete cofinal `PointwiseWindowGood s d`, and then identifies their all-positive-tolerance CountRich supplier statements under the same explicit hNV premise.

The forward implication retains the original M51 signed-selector dependency. It is not a Gamma-independence result. The zero-coefficient reverse implication does not need a selector. Gamma and retained-window receivers remain separate, with no accepted selector chosen here.

The baseline also contains a stronger closed-eighth source under the same explicit nonvanishing premise. A conditional Family003 join was therefore already logically reachable through that stronger route. The new mathematical increment is the weaker one-sided uniform estimate and the direct 43/48 route, not a claim to be the first conditional hNV-to-balanced connection.

Primary sources: [literal balanced receiver](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/S34Slack/Targets.lean), [existing pointwise/balanced adapter](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/FixedPrimeBalancedSelector.lean), and [actual conditional contour tail](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorContourShift.lean). The attributed arithmetic source remains Alpöge / Claude / Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.

## 6. Actual population investigation

The new second-scale estimate does not improve the direct first-scale exponent. A fixed tail |R_d(x)|<=C_d x^(-alpha) yields all original grid samples with the same C_d only when s>=1/2-alpha. For alpha=5/48, the exact frontier is s>=19/48. The stronger closed-eighth source reaches s>=3/8. Neither supplies the required strict interval 0<s<3/8 or arbitrarily small tolerances.

The paper investigation derives a source-specific quantitative restriction using the existing full grid. Define its positive maximum

\[
Q_s(d,Y)=\max\left(0,\max_{0\le j\le K}
R_d(z_j)z_j^{1/2-s}\right).
\]

Every original sample and both endpoints remain included. Q_s is a horizon-dependent diagnostic, not a proposed fixed supplier amplitude. Reusing the existing interpolation and complete-window energy receiver gives

\[
E_d(Y)\le\frac{(Q_s(d,Y)+1/3840)^2}{2s}
(Y^{3s}-Y^{2s})
\le\frac{(Q_s(d,Y)+1/3840)^2}{2s}Y^{3s}.
\tag{B}
\]

Suppose an actual untwisted character modulo 18480 has a zero with displacement delta=Re rho-1/2>0. For a fixed allowed prime satisfying the stated finite-height twist avoidance, the existing actual signed-pole/energy source gives E_d(Y)>=Y^h eventually for every 0<h<3delta. Combining this with (B), for 0<s<delta and 0<e<3(delta-s)/2, gives

\[
\boxed{Q_s(d,Y)+1/3840\ge
\sqrt{2s}\,Y^{3(\delta-s)/2-e}}
\tag{C}
\]

on every sufficiently late full grid. For any proposed fixed amplitude C_d, raise the threshold until the right side exceeds C_d+1/3840. Some original sample then fails. Neither the prime nor amplitude is moved with Y.

The actual bad-prime density source gives the corresponding static grid-good population a power saving; the admissible explicit choice is eta=delta/72. With a positive amplitude function fixed first, the finite-cutoff form is

\[
\forall X\ge X_0\ \forall Y\ge H(X),\qquad
\#\{d\le X:\text{the full grid passes at }Y\}
\le C_0X^{1-\delta/72}.
\tag{D}
\]

There is no asserted rate for H(X), no uniform-in-height density claim, and no conclusion along arbitrary independently cofinal pairs (X,Y). This obstruction does not assume SevenEighthsNonvanishing. It does assume the actual surviving zero and the stated source hypotheses; no such zero is asserted to exist.

A CountRich grid population on a positive null sequence of tolerances would exclude every untwisted character zero modulo 18480 to the right of 1/2. Restricting to a tail of that sequence with s<=1/2 also transfers to the existing S1 energy receiving path. No converse from RH is claimed, and no all-small-tolerance positive population estimate is supplied.

The peer R3-06 recurrent-snapshot interfaces do not provide the needed arithmetic lower count. Their energy conclusions do not automatically bound every grid sample. R3-07's all-height interface retains its full supplier premise and does not provide a CountRich grid population. The full population note, with 24 source/handback identities, gives the detailed derivation, exact remaining positive estimate, and scope limitations.

## 7. Exact receiver for cheaper physical prices

The new interface uses one actual datum D, one family y, and one compatible completion with the same n,k,V,delta,J,Q,g. Its premises retain:

- n>0, n+k=rowDim and linear independence of y;
- the actual physical `IndexLe y delta`;
- the literal short-height comparison V+2delta<=n(H-mr+ell B)+J;
- `FullQuotientCompletion` at that same delta;
- the full signed allowance, including all height/completion/level terms.

Define

\[
J_*=(2\,\mathrm{rowDim}+n)(\ell B)+J+Q+kg-kH,
\qquad B_* = \ell^2 B.
\]

The candidate exposes both inequalities together:

\[
\boxed{nmr\le J_*\le nB_*x^\sigma.}
\]

It also returns the original `RelaxedAggregateReceipt D sigma`. The lower inequality reuses the actual quotient-height receiver and paired cancellation. Affordability remains the explicit upper premise; it is not inferred from a cheaper index price alone.

A new physical price does not automatically reprice an old completion. The caller must provide the completion and short-height comparison at the same chosen price. The level charge is included exactly once. J already accounts for the charged short comparison; 2delta is not charged a second time in J_*.

For use inside `RelaxedAtScale`, instantiate D with the same actual `rebase D0 u h` used by the local price/completion. The original outer parameters remain fixed before the eventual first scale: 0<epsilon<1/100, sigma>=0 and 6epsilon+sigma<eta. Availability is retained for every permitted u through the existing target, or must be replaced only by a separately proved joint-existence adapter. This follow-up introduces no such replacement and chooses neither Gamma nor retained-window selector.

This is the requested receiving interface, not a new physical price or a repetition of the signed-compensation obstruction. The peer-source note identifies R3-02/03/04 proposed inputs and their outstanding all-place/all-twist compatibility obligations.

## 8. Seven proposed roots and formal disposition

| ID | Root suffix | Disposition |
|---|---|---|
| R3-05F.01 | eventual_second_scale_lower_of_power | Compiled; stock exact/type/binder/axiom checks pass; full qualification incomplete |
| R3-05F.02 | eventual_second_scale_lower_critical | Compiled; stock exact/type/binder/axiom checks pass; full qualification incomplete |
| R3-05F.03 | balanced_of_pointwise_windows_lower_power | CANDIDATE_UNCOMPILED |
| R3-05F.04 | balanced_of_pointwise_windows_43_48_tail | CANDIDATE_UNCOMPILED |
| R3-05F.05 | balanced_good_iff_pointwise_windows_of_seven_eighths | CANDIDATE_UNCOMPILED |
| R3-05F.06 | balanced_supplier_iff_pointwise_population_of_seven_eighths | CANDIDATE_UNCOMPILED |
| R3-05F.07 | relaxed_aggregate_and_two_sided_of_common_charge | CANDIDATE_UNCOMPILED |

All names have namespace `Zeta23Arithmetic.Research.Step4Compression.S34Slack`. The seven declarations are not seven independent mathematical advances: the first pair packages one analytic estimate and its critical specialization, four roots are its actual-source compositions, and the last is a receiving interface. The population restriction remains paper-only.

The three expectations were authored before their corresponding candidates and committed before the candidate-source commit. The generic fixture compiled before the generic candidate. Actual expectations expand the original residual, complete cofinal windows, fixed amplitude, exact 5/48 tail and full hNV principal-character exception. No fixture was changed during follow-up qualification.

## 9. What ran and what did not

| Phase | Retained result |
|---|---|
| Independent generic expectation | Compiled, exit 0; object retained |
| Two analytic candidate roots | Compiled unchanged, exit 0; object retained |
| Rigid exact type/universe/binder checks | Both pass in passA |
| Allowed-axiom report | Both report only propext, Classical.choice, Quot.sound |
| Standard positive control | Pass |
| Standard negative controls | All four produce intended rejection |
| Additional wrong-sign comparison | Intended rejection |
| Actual arithmetic dependency preflight | Exit 1, missing Mathlib.olean before candidate elaboration |
| Initial full closure attempt | Generated wrapper layout failure, exit 1; corrected source retained |
| Fresh retry | Fixture import timed out at 240s, runner killed process; empty log |
| Narrower object-bound resume | Unchanged closure-helper compilation timed out at 120s; empty log |
| Complete four-channel closure | NOT COMPLETED; no closure graph pass |
| Fresh named-export stock-kernel replay | NOT RUN |
| Identical-path source/object repeat | NOT COMPLETED |
| Independent dependency reconstruction / alternate checker | NOT RUN / NOT RUN |
| Exact scalar diagnostics | 26/26 in normal and optimized Python; identical output |
| Runtime member recheck | 12,770 members match authenticated release manifest |
| Cached dependency byte recheck | 37,011 objects, 2,180,310,430 bytes, zero mismatches |
| Patch replay and history bundle | Pass as recorded in source identity |
| Scientific admission | False |

The first audit attempt reached and passed both exact comparisons. It then failed because the generated `run_cmd` wrapper separated the closure exporter's output argument incorrectly. This was an audit-source layout error, not a rejection of either theorem. Its corrected wrapper uses the unchanged central layout. The later imports did not complete within the documented resource limits. The cause of the slowdown is not established; no OOM or mathematical rejection is inferred.

Initial candidate and expectation proof objects from successful preflights are retained. The transient passA comparison objects were not copied before the later failed phase, and the next fresh pass cleared that owned stage. No identical object repeat is claimed from those missing passA outputs. The narrower resume explicitly hashes its surviving preflight objects and verifies their source-to-commit, fixture-ancestry, cache and runtime bindings; it still did not reach a closure pass.

The dependency cache comes from the source-pinned R3 GWIN acquisition. Its files were rechecked against the retained inventory; this is not an independent source rebuild and does not transfer GWIN proof receipts to these roots. The original qualifier, comparator, controls and four-channel exporter remain unchanged. The scripts and all failed/blocked receipts are included so the next run can resume at the exact unresolved gate.

## 10. Preserved campaign state and next obligations

All sixteen original owned units, eighteen R2 comparisons and ten prior R3 candidates retain their dispositions. The original frozen denominator remains 186 units, 136 fixtures and five registries. No frozen registry, fixture, original theorem body, selector group or seal was changed. The new proposal is separate from those registries.

Both balanced-selector and power-selector accepted fields remain null. All four original terminal alternatives remain blocked on an independent supplier. `proof_acceptance=false` and `independent_supplier_admitted=false` throughout.

The smallest substantive remaining balanced obligation is the actual rich fixed-prime population of full cofinal grid bounds at arbitrarily small tolerances. The second-scale part can now consume the stated one-sided tail or the actual conditional 5/48 tail directly. If Family003 is not available, an actual lower-tail estimate of the displayed sufficient strength remains a separate analytic obligation; the generic theorem does not prove it.

The physical lanes can deliver a cheaper price to the exact common-family receiver, but must also justify the compatible completion and the full signed budget. All rebase and exponent quantifiers remain those of the original target.

The next formal action is to complete the narrow closure/replay/repeat gates for the two analytic roots and restore the actual arithmetic import cone for the five adapters. No additional generic interpolation theorem or repeated signed-price obstruction is needed.

## 11. Deliverables and audit trail

The patch contains all seventeen follow-up additions. The manifest contains each exact expanded expected proposition, source and fixture hashes, Git identities, all phase results, original ledgers and explicit missing evidence. The evidence ZIP includes the mathematical derivations, population source snapshots, peer-price interface note, preserved review versions, independent reviews, generated comparisons, proof objects that actually exist, all retained successful/failed logs, cache/runtime authentication inventories, portable history and the original follow-up request.

The ZIP member inventory hashes every other payload member. Its CRC and member digests are checked after creation. Outer artifact digests and actual Drive readback belong in the separate delivery receipt. No closure graph, fresh-kernel export or alternate-checker result is included or claimed because none was produced successfully.
