# R2-05 actual-data clearance obstruction and pivot-density requirement

**Result:** a quantitative obstruction for the displayed uniform clearing construction on actual arithmetic data, together with a necessary bound on the number of pivots priced by that construction. Eight Lean proof bodies and independent literal expectations are supplied. The actual-data module remains **CANDIDATE_UNCOMPILED**: after the executor recovered, the pinned compiler's actual-source import preflight stopped at the missing Mathlib umbrella object. Fresh normal and optimized Python algebra controls both succeeded. Neither independent supplier is proved or admitted.

This is an additive R2-05 result. It changes no frozen target, shared M48 source, M50 repair, supplier, terminal or global claim. The starting source is `89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4`.

## 1. Authenticated source and what is new

The following source files were read at the exact starting commit through the GitHub connector, before authoring the candidate.

| Source | Git blob |
|---|---|
| Continuation/M50Population.lean | `739da316cfad247c785018c9bb8e16fac9daf2f2` |
| Continuation/M50RowPositiveRates.lean | `274c54f038662918f5d63527cdde033463e275ea` |
| Continuation/M48ServedClearance.lean | `d3b90cad7bb46a9db9243d23f4a6798b624a3a96` |
| Continuation/M48ServedObstruction.lean | `323fa993759f19ebc1dc4251390b7f50d85fed83` |
| Continuation/M48SelectedPrefix.lean | `6d591cd3a37e0e7090622fc725b97ff0cf18b88a` |
| Continuation/M50TaggedRates.lean | `0ec07d7539663fcd8cb77249ae30edf42b6bfa38` |
| S34Slack/IndependentSupplier.lean | `98552553b10b6cf5d9f28bd0466a5e494eec9cbb` |

The previous slack handback had an Init-only scalar obstruction and a paper explanation of the actual-data bridge. The present candidate supplies the bridge on `Data m48ServedParameters`, the actual M50 asymptotic specialization, all-admissible-rebase transport, and an additional quantitative pivot-density bound. It does not repeat the M50 parser repair or treat the existing hybrid supplier as an independent proof.

The retained arithmetic definitions, collision estimates and source scales preserve Alpöge / Claude / Anthropic attribution, lsernau/grh-lean `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.

## 2. Variables and the exact arithmetic bridge

Fix the actual served example
\[
N_0=18480,\quad d=9239,\quad p=535919.
\]
The source proves the two primality facts and order-one served-prime property. The prime d is in the allowed residue class. For an arbitrary actual datum D of these parameters, abbreviate
\[
\ell=D.\mathrm{logB},\quad B=D.\mathrm{budget}>0,\quad
m=D.m,\quad E=D.\mathrm{m48ProjectedClearance}(p),\quad
\chi=D.\mathrm{collisionSum}(p,\varnothing),
\]
and set
\[
C=18480\cdot535919=9{,}903{,}783{,}120.
\]
Here B is the source budget. The per-row relaxed allowance is
\(\ell^2 Bx^\sigma\); it must not be confused with B itself.

The source ceiling and floor definitions give
\[
E\ge m\chi-2\,\mathrm{loss}(p).
\]
Indeed, the unmarked exponent is at least
\(m\chi+\mathrm{loss}(p)-\mathrm{gain}(p)\), the hybrid exponent is at most
\(3\mathrm{loss}(p)-\mathrm{gain}(p)\), and their exact difference is E.
The singleton allowed-loss bound and \(\log p\ge1\) imply
\(3\mathrm{loss}(p)\le B\), hence
\[
m\chi\le E+B.
\]

The first collision at order one gives
\[
\frac{\#\mathrm{tops}\,a}{p}\le\chi.
\]
The actual infinite-place count satisfies
\(f\le18480\,\#\mathrm{tops}\), and the source definition is
\(B=fa\ell^3\). Combining these statements proves the new actual-data bound
\[
\boxed{mB\le C\ell^3(E+B).}
\]

The candidate proof derives every part from the literal source functions. It does not add a collision, loss, depth, determinant or supplier premise to this theorem.

## 3. Actual M50 power scales defeat uniform all-row payment

For every actual datum, \(\ell\ge64\). For S>=1, the bridge implies
\[
2C\ell^5S<m\quad\Longrightarrow\quad\ell^2BS<E.
\]
To see this, suppose E<=ell²BS. Since ell²S>=1, also B<=ell²BS. Then
\[
mB\le C\ell^3(E+B)\le2C\ell^5BS,
\]
contradicting the strict cutoff after multiplication by B>0.

At actual M50 scales,
\[
\ell=x^\varepsilon,\qquad m\ge x^{1/2}.
\]
If epsilon and sigma are fixed with epsilon>0, sigma>=0 and
\(5\varepsilon+\sigma<1/2\), strict power absorption supplies a threshold X such that, for every x>=X and every actual datum satisfying those two first-scale identities,
\[
\ell^2Bx^\sigma<E.
\]
The threshold is chosen before D, the second scale u and the row dimension.

The frozen supplier's hypotheses
\[
0<\varepsilon<1/100,\quad\sigma\ge0,\quad
6\varepsilon+\sigma<\eta\le1/2
\]
imply this strict gap. The stronger normalized estimate underlying the result is
\[
\frac{E}{\ell^2Bx^\sigma}
\ge C^{-1}x^{1/2-5\varepsilon-\sigma}-x^{-2\varepsilon-\sigma}.
\]
Its growing exponent is strictly larger than epsilon. Thus the literal uniform allowance is eventually exceeded; this is not repaired by choosing another fixed permissible small epsilon or sigma.

The candidate's formally stated eventual theorem proves the strict overrun. The displayed normalized inequality and divergence explanation are mathematical corollaries of its actual-data bridge, not separate claimed compiled Lean roots.

### Second-scale and family order

The source definition
```lean
def rebase (D : Data P) (u : ℝ) (h : ValidRebase D u) : Data P :=
  {D with logX₁ := u, scale := h}
```
preserves the first-scale x and logB, as well as m, a, s and the budget. The local clearance exponent may depend on the rebase; the proof applies to that actual rebased datum. Consequently the bound holds simultaneously for every admissible u, including every u in the frozen second-scale window.

For every n>0 it gives
\[
n\ell^2Bx^\sigma<nE\log p.
\]
This is the logarithmic price of the displayed diagonal clearing matrix. No row family or rational scale is reselected to establish this comparison. The theorem covers every positive dimension, including the dimension of any caller's actual common family.

If R>=0 collects other allocated costs, then
\[
nE\log p+R\le n\ell^2Bx^\sigma
\]
is impossible. The nonnegative condition is explicit and essential: the actual relaxed aggregate contains signed terms, including a negative height contribution. A separately proved compensating offset is not excluded by this theorem.

## 4. Quantitative response: how few uniformly priced pivots are necessary

The actual source scales already give
\[
\ell^{50}\le m,\qquad\ell\ge64.
\]
Since
\[
64^6=68{,}719{,}476{,}736>2C=19{,}807{,}566{,}240,
\]
they imply, for every actual D and without another largeness assumption,
\[
2C\ell^3\le\ell^9\le\ell^{50}\le m.
\]

Suppose r pivots are all charged the universal exponent E and their price is paid by an allowance for n rows:
\[
rE\log p\le n\ell^2BS.
\]
Multiply the bridge by r. Use log p>=1, the displayed price and
\(C\ell^3Br\le mBr/2\). Cancelling B>0 gives
\[
\boxed{mr\le2Cn\ell^5S.}
\]
Specializing to the actual M50 relation ell=x^epsilon and S=x^sigma gives
\[
\boxed{r\le19{,}807{,}566{,}240\,n\,x^{5\varepsilon+\sigma-1/2}.}
\]
Both n and r range over all natural numbers, including zero. For n>0 this is a bound on r/n. Under the original strict exponent budget with eta<=1/2,
\[
5\varepsilon+\sigma-1/2<-\varepsilon.
\]
Thus a positive fixed fraction of uniformly expensive pivots cannot be paid eventually. A bound r<=rowDim alone does not establish the needed shrinking fraction.

This result does **not** show that all actual nonintegral pivots have exponent E, that the displayed uniform matrix is optimal, or that an independently proved signed aggregate compensation is impossible. It provides a quantitative necessary condition for this particular pricing method.

## 5. Exact polynomial and boundary controls

Let
\[
U=C\ell^3(E+B)-mB,\quad
V=n\ell^2BS-rE\log p,\quad
W=m-2C\ell^3.
\]
The pivot estimate has the exact nonnegative-multiplier certificate
\[
(2Cn\ell^5S-mr)B
=2rU+2C\ell^3V+rBW+2C\ell^3rE(\log p-1).
\]
Every multiplier and slack is nonnegative under the stated actual-data and pricing assumptions.

The finite strict-cutoff contradiction has the exact identity, with A=ell²BS,
\[
C\ell^3(A-E)+C\ell^3(A-B)+U=(2C\ell^5S-m)B.
\]
Its left side would be nonnegative and its right side negative.

An independent JavaScript BigInt polynomial checker executed through functions.exec after the filesystem executor failed. Both polynomial differences were exactly zero. In total **14 algebra and boundary controls passed**. They also cover n=0, r=0, negative signed offsets, the distinction between an annihilator and an optimal denominator, three exact rational exponent choices, and equality boundaries.

The Python/SymPy version was written before the outage. Its original normal-mode completion receipt could not be collected, and the original optimized-mode command failed to create a process. After the executor recovered, both modes were rerun: normal Python and `python3 -O` each exited 0 with **14/14 PASS_CONTROLS_ONLY**, using Python 3.12.16 and SymPy 1.14.0. Their JSON outputs are byte-identical with SHA-256 `35e5890c214883447952d4032ff411767466a613839935b78556f6c2bc46a465`; both stderr logs are empty. These are fresh successful reruns, not recovered claims about the interrupted processes. Neither the Python nor JavaScript checks are Lean compilation, exact-type acceptance, an arithmetic sample, or an alternate kernel. No finite control is counted as a general arithmetic proof.

## 6. New peer input and the smallest remaining price lemma

The subsequently available R2-02 source was read at immutable commit
[`31de9523a43d2cabe44766b3549164923c253f27`](https://github.com/HMarcusWH/zeta-23-lean/commit/31de9523a43d2cabe44766b3549164923c253f27).
Its `M48PhysicalIndexTransfer.lean` blob is
`5d98ee4cfbd51f6abf82bedb9a43a3a5e5534e1a`.

It constructs actual source depths using the marked preimage lattice enlarged by the kernel of the actual scaled projected-row map. For each fixed physical caller family, the depths v_i<=jetCeil(p) are chosen before the allowed multifold twist. Quotient pivots and clearing matrices may depend on the twist. The actual determinant exponent is
\[
\sum_{j\in J}\min(v_j,E_p).
\]

Our uniform-E density obstruction does not rule out this improved construction. We have not imported the unmerged peer source or promoted it to compiled status.

The smallest numerical input for R2-03/04 is an affordable price for **that same** source-selected q and y. For every required actual rebase, one must bound the displayed sum uniformly over the allowed local places and twists by a prime price c_p, then control the sum of those prices (including the level-prime contribution) by a common delta. The same delta, row family, short witness and quotient completion must satisfy the literal relaxed aggregate
\[
(2\,\mathrm{rowDim}+n)(\ell B)+J+Q+kg-kH
\le n\ell^2Bx^\sigma.
\]
A total price independent of the place/twist must be obtained even when the tested depths or pivot set depend on them.

The constructive next task is therefore a source-depth distribution or quotient-price estimate for the actual family, or an independently proved signed aggregate compensation. Neither the old row-dimension cap nor a scalar cancellation lemma supplies that estimate. No new R2-06 population supplier is assumed.

## 7. Public roots and frozen literal expectations

All eight new roots have prefix
`Zeta23Arithmetic.Research.Step4Compression.S34Slack.`

| Root suffix | Independent literal expectation |
|---|---|
| served_clearance_scaled_lower | R2S34SlackActualClearanceExpected.ScaledLower |
| served_clearance_over_power_allowance | R2S34SlackActualClearanceExpected.FinitePowerObstruction |
| eventual_served_clearance_over_power_allowance | R2S34SlackActualClearanceExpected.EventualPowerObstruction |
| eventual_rebased_uniform_logprice_over_power_allowance | R2S34SlackActualClearanceExpected.RebasedUniformPriceObstruction |
| eventual_no_nonnegative_uniform_price_allocation | R2S34SlackActualClearanceExpected.NoNonnegativeAllocation |
| served_clearance_scale_absorption | R2S34SlackActualPivotDensityExpected.ScaleAbsorption |
| served_uniform_pivot_budget_bound | R2S34SlackActualPivotDensityExpected.FinitePivotBudget |
| served_uniform_pivot_density_at_scale | R2S34SlackActualPivotDensityExpected.ActualPowerPivotDensity |

The full literal types are in [ActualClearanceExpected.lean](expected/ActualClearanceExpected.lean) and [ActualPivotDensityExpected.lean](expected/ActualPivotDensityExpected.lean). They refer to actual data definitions and do not alias candidate propositions.

The first five expectations were committed locally before candidate source in
`7fb6061fac64ff7d1b0a2e057c037675be43159f`.
The pivot expectations were committed before their proofs in
`99407d5ea746f8580d4b11b8ba6d3df98f7a7a34`.
The coordinator owns any connector-based reconstruction/publication of these histories.

## 8. Qualification and delivery limits

The source file and the two expectation files were written successfully before the executor outage. Their connector-delivered reconstruction was checked against the exact recorded local SHA-256 values and matched byte for byte. The check consumer also matched its recorded local SHA-256.

The candidate source SHA-256 is
`6a5137d4b8260d23aeafe0c5e89cc6a95484d69ea632a28f2d619d3c2448c916`.
Its Git blob is
`f126d4db8c9c41957d8cf479b6c5548df4d8b8fe`.

The actual failure was:
```text
exec-server transport disconnected; failed to resume exec-server session:
recovery timed out after 45s
```
It occurred while starting/collecting the initial local control processes, before an actual-data candidate compilation completed. The executor later recovered and the fresh Python reruns passed as recorded above. The historical outage is not a rejected theorem.

The final recovered-run blocker is more specific. The actual unchanged `Zeta23/Step4Compression/Common/Definitions.lean` imports `Mathlib`. The recovered Lean 4.35.0 compiler was invoked on that exact source and returned exit 1 at its first import:

```text
Zeta23/Step4Compression/Common/Definitions.lean:1:0: error:
object file '/workspace/scratch/ea6e8b13419d/mathlib/.lake/build/lib/lean/Mathlib.olean'
of module Mathlib does not exist
```

The four inspected cache source heads equal the required Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; their union contains 2,282 module objects, while the actual umbrella source has 8,626 direct imports. None supplies `Mathlib.olean`. Matching source heads is not an independent authentication or rebuild of those inherited objects. The frozen import was preserved; no substitute definition or shortened import was used to claim acceptance.

The source preflight records zero candidate proofs compiled and no fresh object produced. Its evidence is `environment_work/recovered_evidence/actual_common_definitions_preflight.json` and the companion `.log`; the log SHA-256 is `365e77f02489e9dcdafd13ef0e941571630b1c40f376775adbd6833934d1e574`. The checked source blob is `8551dde2f3642299b6d962cc3b25b9cfd9d62e3a`, SHA-256 `8c0005c59068b4bc82ecfb1bb2a4dda8807eb4c1c60828cfb3ba5fdf2b3640d9`. This is a dependency-object block before candidate elaboration, not a proof failure.

The recovered Python commands, exit codes, output hashes and empty stderr hashes are separately recorded in `relaxed_work/clearance_controls_recovered_receipt.json`, SHA-256 `755ccb352116d7178c964c1e4041b32522014ae779a05a432b664c1df0d65153`.

| Phase | Result for these eight roots |
|---|---|
| Mathematical derivation and source authoring | Completed; actual-data obstruction and necessary density bound |
| Independent literal expectation authoring | Completed before corresponding proof bodies |
| Stock compilation | CANDIDATE_UNCOMPILED / BLOCKED_ENVIRONMENT: missing Mathlib.olean at actual-source import preflight |
| Exact proposition, universe and binder checks | Not executed |
| Axiom and full transitive value/type/structural/instance closure | Not executed |
| Fresh retained-object repetition and raw graph equality | Not executed |
| Independent dependency rebuild/authentication | Not completed |
| Alternate kernel and kernel-negative controls | Not executed |
| Exact JavaScript algebra/boundary controls | 14/14 PASS, narrowly scoped |
| Python normal and optimized controls | Fresh reruns exit 0; 14/14 PASS_CONTROLS_ONLY in each mode; byte-identical outputs |
| Independent supplier or terminal closure | OPEN_MATHEMATICS |
| proof_acceptance / independent_supplier_admitted | false / false |

The next verification task is the pinned Lean 4.35.0 compact-stage compilation of the two literal expectation modules, this actual-data source, and `checks/ActualClearanceCheck.lean`, followed by the required central qualification phases. An import or infrastructure failure must not be recorded as a proof failure or acceptance.

The positive-row 23/2 price and ell>=64 remain available in the existing actual M50 receipts. They do not construct the missing independent receipt. The two original supplier alternatives and all four original terminals retain their open independent-input obligations.

