# R3-05 follow-up — Exact receiving interface for a cheaper physical price

**10 December 2026. Interface source only; no affordability or supplier admission.**

The existing source already contains the physical-index receiver, fixed-family completion receiver, signed cancellation, rebase route, strict exponent absorption and both analytic alternatives. This follow-up adds one small public adapter exposing the two-sided intermediate that is currently internal to `paid_power_of_relaxed_aggregate`. It does not duplicate the signed-compensation obstruction or claim a new arithmetic estimate.

## 1. Receiving contract on one actual datum

Fix `P : Parameters`, `D : Data P`, and exactly one tuple

```
(n k : ℕ) (y : Fin n → D.rows) (V δ J Q g σ : ℝ).
```

A physical-price result can be received when it supplies, or is joined to, these original target premises:

| Input | Exact role |
|---|---|
| `0 < n` | Positive selected rank, required before later cancellation of n |
| `n + k = D.rowDim` | Dimension equation for this completion |
| `LinearIndependent ℂ y` | Independence of these literal rows |
| `D.IndexLe y δ` | All-prime, all-place, all-permitted-twist physical index at this same δ |
| `V + 2δ ≤ n(H − m r + ℓB) + J` | Charge identification for this same ordinary covolume exponent and index |
| `FullQuotientCompletion D n k y V δ Q g` | Full actual completion, local recombinations, reciprocal height and costs on these same rows |
| `(2 rowDim+n)ℓB + J + Q + kg − kH ≤ nℓ²B x^σ` | Actual full signed power allowance, still an explicit arithmetic obligation |

Here `H=D.mainHeight`, `r=D.remainder`, `m=D.m`, `ℓ=D.logB`, `B=D.budget`, and `x=D.x`. The adapter does not replace any of these fields by an independently selected scalar or datum. No positivity assumption on δ, J, Q, g or H is added.

The new candidate is

```
Zeta23Arithmetic.Research.Step4Compression.S34Slack.
  relaxed_aggregate_and_two_sided_of_common_charge
```

It returns the actual `RelaxedAggregateReceipt D σ` and, on the very same input tuple,

\[
 n(D.m\,D.\mathrm{remainder})\le J^*\le
 n\,D.\mathrm{logB}^2D.\mathrm{budget}\,D.x^\sigma,
\]

where the literal signed expression is

\[
J^*=(2D.\mathrm{rowDim}+n)(D.\mathrm{logB}\,D.\mathrm{budget})
 +J+Q+kg-kD.\mathrm{mainHeight}.
\]

The lower inequality is derived from the existing `full_quotient_height_receipt`, `lower_of_height_receipt`, and `S34Plus.aggregate_covolume_budget_cancel`. It is not replaced by a hypothesis on a synthetic aggregate. The upper inequality is the exact supplied budget. The adapter exposes both before the existing positive-rank cancellation.

This is an engineering interface extraction of deductions already used inside `paid_power_of_relaxed_aggregate`; it is not counted as new affordability mathematics.

## 2. How the physical-price lanes connect

### Existing common-base matrix receiver

For one `w : M48SelectedPrefix D`, the existing

```
m48_selected_index_of_exceptional_places D w price nonneg total hard
```

produces `D.IndexLe w.y δ`. Its `price : ℕ → ℝ` is selected before all local choices. Its `hard` input is the actual `M48ExceptionalMatrices D w price`, so every p-adic place and coprime multifold twist is covered on the same rational scale and rows. Its finite total includes the level prime if the full exceptional set is used.

Consequently no new physical matrix-to-index wrapper is needed here. Once that result is qualified, supply its `IndexLe` conclusion to the new receiving adapter with `n=w.n` and `y=w.y`.

### R3-03 proposed rowwise tested price

The inspected peer root `selected_tested_row_index` already outputs

\[
\mathrm{IndexLe}(w.y,\delta),\quad
\delta=L_N+\sum_{p\in E_D\setminus\{N\}}
  \left(\sum_i e_{p,i}\right)\log p,
\]

where

\[
L_N=|w.t|\,\dim_\mathbb C D.\mathrm{Column}\,
 (D.\mathrm{allowedLoss}(N)\log N).
\]

Its exponents are fixed before every place and permitted twist. Its index conclusion has no affordability premise. The remaining task is therefore the actual cost bound and the compatible completion, not another diagonal-matrix wrapper.

The source-specific two-tier selection returns an actual w, with its q and translate set identified and its sharp ordinary bound preserved. All downstream receipts must use that returned w; the existence of a cheap family and the existence of an unrelated completion do not establish compatibility.

This proposed peer source was inspected at `fd74c56f6ba3dc0b8279d1cf2ad1465ebcf3015a`. It is not imported into the new adapter and no fresh proof qualification is attributed to it.

### R3-02 proposed intermediate matrix price

The inspected `m48_marked_intermediate_family_matrix` fixes a place and full mark before choosing its integer index exponent l. It supplies one matrix for the caller family and all permitted twists, with a remaining scalar factor `p^(jetCeil p-a)` and determinant divisibility controlled by `l * |t|`.

That can inform a physical price only after the actual residual scalar clearing, determinant-to-norm translation, and a common majorant across every place/full mark have been supplied. At the formal level, a per-place bound is not yet a `price p` chosen before all places. The receiving interface requires the resulting genuine `IndexLe` or full exceptional-matrix certificate; it does not infer a uniform price from a place-dependent source estimate.

This proposed peer source was inspected at `44964256cab43caaa705f900a0ddccfbbb4cb162`. It remains an explicit future input, not a joined receipt in this branch.

### R3-04 proposed source-depth and scale work

The inspected universal-source-depth theorem is uniform in translates and permitted twists at a fixed place and full mark. Its joint-translate filtration preserves the actual sum kernel, including cancellation between different translates. Neither fact alone supplies the all-place logarithmic determinant total needed here.

The common-scale credit result is a separate proposed source theorem. Replacing q changes the physical rows unless a literal transport is proved. A price bound after a different scale or reselection is not silently assigned to the original y.

This source was inspected at `9f3451e5a729c85b3550183ef269ab6a4d1befab`. No unqualified peer root is used by the adapter.

All inspected peer source files, exact Git blobs, SHA-256 values, sizes, heads and trees are recorded in `peer_source_observations.json`.

## 3. Completion and charge compatibility

A newly cheaper `D.IndexLe y δ_new` does not automatically reprice an old `FullQuotientCompletion D n k y V δ_old Q g`. The completion contains an actual loss sequence e with `∀ U, Σ e ≤ δ`, together with the local matrices and paired height data. One must construct the completion at δ_new, or prove that this same completion's e satisfies the smaller bound. The new adapter requires the correct δ in both inputs, so it cannot make that invalid join.

For the ordinary selected bound

\[
V=n(H-mr+\ell B),
\]

the standard compatible charge is `J=2δ`. For a genuinely supplied sharp ordinary bound

\[
V=n(H-mr+\ell B-2\log d),
\]

the charge can instead be `J=2δ−2n log d`. The completion must use that same V. The adapter retains the exact inequality `V+2δ ≤ n(H-mr+ℓB)+J`; it does not assume either assignment without its source bound.

The level cost is counted once inside δ: either in the full exceptional-place sum or as `L_N` plus a sum over the erased set, never both. The fixed factor `2δ` belongs to the original paired-height charge identification. Once it is included in J, the final J* expression does not add another `2δ` or a second separate level charge.

The existing `selected_prefix_common_completion` is a conditional route from the literal selected `IndexLe` to a completion and paired lower bound. Its displayed version uses the ordinary V above. A sharper V needs its own actual fixed-completion construction or a checked transport; this interface does not invent one.

## 4. Original rebase and exponent quantifiers are unchanged

The adapter is applied pointwise at

```
D' := rebase D u hv
```

with every row, price and completion typed over D'. For the existing supplier route, retain the original outer order:

```
∀ P, P.N₀ = 18480 → AllowedPrime ⟨P.d, P.d_prime⟩ →
∀ η > 0, ∃ ε σ,
  0 < ε ∧ ε < 1/100 ∧ 0 ≤ σ ∧ 6*ε + σ < η ∧
  ∀ᶠ x in atTop,
    ∃ D, D.x = x ∧ D.logB = x^ε ∧
      (towerDeg D.s)/D.logB ≤ #D.thick ∧
      0 < (#D.thick : ℝ) ∧
      (towerDeg D.s)/#D.thick ≤ exp (10^6 * D.logX) ∧
      ∀ u ∈ Icc (10^6 * D.logX) ((10^6 * D.logX)^2),
        ∃ hv : ValidRebase D u,
          RelaxedAggregateReceipt (rebase D u hv) σ.
```

The quantities ε, σ and the first-scale source D are fixed before the selector chooses u. The original source fixes the coefficient `(towerDeg D.s)/#D.thick` before that choice. At each required u, the adapter's receipt must come from one compatible tuple at `rebase D u hv`. Rows may depend on u as the original target permits; fields belonging to different u or different data may not be mixed within one receipt.

`ValidRebase` is unchanged:

```
10^12*P.c ≤ log D.logB ∧ 100*log D.logB ≤ D.logX ∧
10^6*D.logX ≤ u ∧ 10^6*u ≤ D.logB ∧ 6*log u ≤ log D.logB.
```

This follow-up uses the existing uniform-in-u route. An isolated u with an affordable family is not substituted for it. A genuine joint-existence alternative would have to prove affordability and the signed selector inequality at the same u on the same original data and coefficient. No such alternative is asserted or packaged here.

After the pointwise receipts, use the existing `relaxed_upper_of_selector` and `eventual_upper_of_strict_exponent_slack`. No second rebase or modified error function is introduced. There is no need to duplicate `RelaxedAtScale` or its supplier definition in new source.

## 5. Gamma and retained-window alternatives remain separate

The cheaper-price adapter is selector-free. The two existing conditional receivers are kept distinct:

| Alternative | Existing conditional receiver | Selector dependency |
|---|---|---|
| Gamma | `rh_of_relaxed_power_supplier` | `GWIN.exists_window_sub_mul_le_gamma` |
| Retained | `rh_of_relaxed_power_supplier_retained_window` | `retained_selector` |

They share the same actual relaxed supplier premise but not the same analytic dependency. No accepted alternative is selected by this work. The analogous balanced-selector group and all four existing terminal variants remain unchanged; their current hybrid bodies are not relabelled independent endpoints.

## 6. Source, expectation and verification boundary

The source baseline used for these existing receiving definitions is `9f62bf89b4e86adcdfea155c2322859bed000bdd`. The parent owns live-head reconciliation. Peer sources are read-only observations, not imports or admissions.

`CommonChargeReceiverExpected.lean` was frozen before `CommonChargeReceiver.lean` existed. `fixture_freeze.json` records its exact SHA-256, byte count and creation order. The expected proposition expands every input and both sides of the actual signed expression; it does not alias a new supplier predicate.

The only candidate root is `relaxed_aggregate_and_two_sided_of_common_charge`. `CheckCommonChargeReceiver.lean` is its typed consumer and axiom-query source. These files are uncompiled. Rigid type/universe/binder checks, four-channel closure, fresh kernel repetition, dependency qualification and an alternate checker remain unexecuted for this adapter. This follow-up has not run or replaced any project qualification stack.

No new arithmetic affordability is claimed. No original frozen statement, registry, candidate source, peer path, PR head or main ref was modified by this subtask. All work is confined to `followup/aggregate`.
