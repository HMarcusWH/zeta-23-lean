# S34+.S handback — 9 December 2026

**Disposition: partial technical delivery; independent supplier and terminal closure remain OPEN.**

This review repairs the M50 population notation at source level, binds the active replay to the repaired bytes, preserves eight newly checked supporting theorems, and identifies the unpaid arithmetic precisely. The complete M50 module, six receiving conclusions and four terminal variants were not compiled or qualified in this work. The executor became unavailable during the exact-pin dependency setup.

## 1. Exact source and scope

| Item | Identity |
|---|---|
| PR baseline, refreshed before publication | `35de178dbbca5700ec884f368ec7849075a296fe` |
| Baseline tree | `d5de256b4896caeb40e51479943992fd6701e4c7` |
| PR | [#333](https://github.com/HMarcusWH/zeta-23-lean/pull/333), open, draft, unmerged at readback |
| Main | `f6471f0e2027e2aaaca1315e0768826ee01e5840` |
| Contract registry blob | `35e3a76164f898cb8fac8183827d52e953d46e92` |
| Paper implementation map blob | `e3bdf133614e21017687dc3ea789dee40137ab09` |
| Current compact compiler requirement | Lean 4.35.0 |
| Required compact Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Standalone proofs' actual compiler | Lean 4.35.0, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Actual compiler executable SHA-256 | `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38` |

The isolated review branch changes three existing files: M50Population.lean, its active replay source binding/preflight, and the corresponding binding regression. The files in this directory are additive review artifacts. No frozen expected fixture, registry, historical source lock, arithmetic/publication seal or global claim flag was changed. The new review files are not imported by the production supplier.

The attached assignment and its linked master revision 2, reviewed specification, M50 report and relevant M48/M51 source were inspected. The master revision reproduced the supplied SHA-256 `871ce1d270ec04e2075350377dc3d30be894ab05cc282e028acaa16697cd066b`. This report is an evidence overlay; frozen intake statuses are preserved.

## 2. M50 source repair

The earlier [prime job 147932143183](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48194939065/job/147932143183) actually failed at M50Population.lean:24 with an unexpected `:=`, followed by synthesis and unsolved-goal errors. The exact current source retained the same compact expression.

The patch changes only the local inequality's notation and layout:

```lean
have hgap : (5 : ℝ) * ε ≤ s := by
  dsimp [ε]
  linarith [min_le_left (s / 12) (1 / 200 : ℝ)]
```

The definition remains `ε = min (s/12) (1/200)`. Mathematically, for `s > 0`,
`5ε ≤ 5s/12 < s`; the original tolerance and all selection quantifiers are preserved.

| M50 source | Git blob |
|---|---|
| Original | `481ca86d594d4aaa87e1bff5b5c61d74ba311e1e` |
| Repaired | `739da316cfad247c785018c9bb8e16fac9daf2f2` |

Repaired SHA-256: `32c6c8ea05086aefdf7bfe7796d4827e6a76834d8be7556bd4c0c128d4875825`.

The active `continuation-m50-population-attributed` entry in replay_successor.py now names those repaired bytes and has an M50 preflight. The regression checks its unique active binding. The independent M50PopulationExpected fixture, including its freeze and blob, is unchanged.

**Boundary:** this is a reviewed source repair with passing source controls. Neither an isolated parser probe nor the real-valued inequality elaboration completed before the executor outage. Do not record this as a full M50 compiler PASS.

The five existing expected-type checks are ParameterBalanced, AllowedTolerance, SelectorFreeTargets, PopulationTargets and SixOfTagged. The last checks six conclusions, with both `M50TaggedSupply` and `M50SelectorSchedule` still explicit.

## 3. New Lean-checked mathematics

Both standalone files compiled with the exact Lean 4.35.0 executable above and exit code 0. They need no Mathlib or project arithmetic. Their full proof bodies are included.

| File | Fully qualified theorem |
|---|---|
| [RelaxedBudgetScalar.lean](RelaxedBudgetScalar.lean) | `S34SlackAudit.tagged_aggregate_headroom` |
| Same | `S34SlackAudit.coarse_clearance_over_relaxed_budget` |
| [SignedQuantifierControls.lean](SignedQuantifierControls.lean) | `S34SlackQuantifierControls.coefficient_after_scale` |
| Same | `S34SlackQuantifierControls.signed_selector` |
| Same | `S34SlackQuantifierControls.no_common_coefficient` |
| Same | `S34SlackQuantifierControls.positive_bound_counterexample` |
| Same | `S34SlackQuantifierControls.candidates_cofinal_at_each_scale` |
| Same | `S34SlackQuantifierControls.no_fixed_eventual_candidate` |

The two ordered-ring proofs print only propext, Classical.choice and Quot.sound. Five quantifier controls print only propext and Quot.sound; candidates_cofinal_at_each_scale uses no axioms. No sorry, admit, new axiom or native_decide appears in these files. No alternate-kernel or full project closure receipt is claimed.

### Exact budget margin

From `0 ≤ nL`, `64 ≤ ell` and `2J ≤ 23nL`, the checked theorem proves

```text
128 J ≤ 23 n (ell L).
```

For positive actual `nL`, this gives `J/(nB*) ≤ 23/128` with `B*=ell L`. It formalizes the numerical headroom of an existing paid receipt; it does not construct one.

### Why the coarse all-row price is not repaired by small power slack

The second checked theorem proves the following universal algebraic implication:

```text
B > 0, C ≥ 0, C ell³ ≥ 0,
ell³ ≤ ell⁵ S,
mB ≤ C ell³(E+B),
2C ell⁵ S < m
    ⇒ ell² B S < E.
```

The source-level bridge uses the existing served fixture `d=9239, p=535919`,
`C=18480p=9,903,783,120`, `B=D.budget`, `ell=D.logB`,
and `E=D.m48ProjectedClearance p`. The collision lower bound, floor/ceiling formulas and allowed-loss bound lead to `mB ≤ C ell³(E+B)`. At `ell=x^ε`, `m≥sqrt x`:

```text
E / (ell² B x^σ)
  ≥ C⁻¹ x^(1/2 − 5ε − σ) − x^(−2ε − σ).
```

For `6ε+σ<η≤1/2`, the first exponent is greater than `ε>0`; the ratio tends to infinity. Thus the literal all-row matrix `p^E I_n`, priced at `nE log p`, cannot be paid by a nonnegative allocation of the relaxed allowance.

**The actual-data bridge and asymptotic specialization are paper derivations in this handback, not newly compiled Lean theorems.** This only rejects that coarse construction/price. It does not lower-bound the optimum index, exclude cheaper pivots, exclude independently proved aggregate offsets, or disprove the supplier.

Source: [M48ServedClearance](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ServedClearance.lean) and [M48ServedObstruction](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48ServedObstruction.lean).

### Quantifier controls

The checked signed countermodel has two observations of one coefficient:

```text
H(A,false)=2A−L,  H(A,true)=L−2A.
```

Every scale admits an allowed coefficient with zero residual, and every fixed coefficient admits a scale with nonpositive signed observation. Nevertheless the two residuals add to `2L`, so no common coefficient bounds both by `q<L`. The positive-bound instance uses `L=2,q=1`.

The final two proofs show that a cofinal set of suitable labels at each finite scale does not yield one fixed label suitable eventually. These are logical countermodels, not actual prime-error or polar functions. They protect the exact quantifiers without claiming the frozen arithmetic target is false.

## 4. S34S.04 definition comparison

Source inspection confirms that the actual definition has the required sign and order:

```text
0<s ∧ 0<C ∧ 2≤x ∧
∃ A∈[0,exp t], ∀u∈[t,t²],
  R_M(x)−R_M(exp u)+A R_1(exp u) ≤ C x^(−1/2+s),
t=10^6 log x.
```

The same fixed prime occurs in both errors. balancedGood fixes `d,C` before arbitrarily late complete first-scale windows.

[S34SlackDefinitionExpected.lean](S34SlackDefinitionExpected.lean) independently spells out the literal residual, good-prime and supplier propositions. Its RHSs do not refer back to the candidate balanced_residual/balancedGood definitions. [S34SlackDefinitionCheck.lean](S34SlackDefinitionCheck.lean) supplies separate proposed `rfl` consumers.

**Both files are source-authored and uncompiled. S34S.04 is not promoted to qualified.** To replay, copy them into the authenticated stage with the companion expected file available as module S34SlackDefinitionExpected, compile the expected file, then the consumer. Preserve the existing frozen fixtures.

Source: [Common/Definitions](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23/Step4Compression/Common/Definitions.lean), [S34Slack/Targets](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/S34Slack/Targets.lean).

## 5. Exact independent arithmetic still unpaid

### Relaxed power

The frozen target remains:

```lean
∀ (P : Parameters), P.N₀ = 18480 →
  AllowedPrime (⟨P.d, P.d_prime⟩ : Nat.Primes) →
  ∀ η > 0, ∃ ε σ : ℝ,
    0 < ε ∧ ε < 1 / 100 ∧ 0 ≤ σ ∧ 6 * ε + σ < η ∧
    ∀ᶠ x : ℝ in atTop, RelaxedAtScale P ε σ x
```

After one actual first-scale datum D is selected, the unpaid part is:

```lean
∀ u ∈ Icc (1e6 * D.logX) ((1e6 * D.logX)^2),
  ∃ h : ValidRebase D u,
    RelaxedAggregateReceipt (rebase D u h) σ
```

This requires actual `n k y V δ J Q g`, positive n, the dimension identity, linear independence, the index bound, short inequality, same-prefix FullQuotientCompletion, and the literal aggregate budget. A scalar remainder bound cannot manufacture those witnesses.

The datum D and amplitude A are fixed before u. The frozen target allows the selected row family to depend on the actual rebase; within each receipt the short and completion data must use the same prefix. Requiring one row family across all distinct rebases would be an additional condition.

The universal M50TaggedSupply is a stronger sufficient premise, not the minimal frozen target. It remains unpaid independently.

### Balanced windows

The current source already proves, conditionally on the stated eighth-power tail at each fixed prime, an equivalence between balancedGood and PointwiseWindowGood. Its eighth-power population route reaches `s≥3/8`.

The missing first-scale input below that range is:

```lean
∀ s : ℝ, 0 < s → s < 3 / 8 →
  CountRich {d : Nat.Primes | PointwiseWindowGood s d}
```

Here PointwiseWindowGood means one allowed d, one C_d>0, and arbitrarily late complete `[Y,Y^(3/2)]` windows on which the actual error satisfies `R_d(x)≤C_d x^(-1/2+s)`. This reformulation uses the separately required tail and selector dependencies; it does not silently replace the frozen balanced target.

A signed second-scale selector, including the 5/48 contour-rate construction, does not supply this first-scale estimate. Source: [FixedPrimeBalancedSelector](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/Continuation/FixedPrimeBalancedSelector.lean).

### Present supplier provenance

Both named supplier bodies already exist. Relaxed power uses
`m26_relaxed_power_of_full shared_targets_via_m48_hybrid.2.2.2.2.2.2.2`.
Balanced windows uses the twelve-remainder receiver from
`m50_tagged_supply_of_m48_hybrid`.

The hybrid's exceptional-prime branch retains `exists_indexDvd_Bmu_divisible`; level-prime inputs are also retained. These must retain Alpöge / Claude / Anthropic attribution and the recorded source pin `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`. The four terminal bodies consume those hybrid suppliers. Their names do not establish independent provenance.

Sources: [IndependentSupplier](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/S34Slack/IndependentSupplier.lean), [M48HybridNormalization](https://github.com/HMarcusWH/zeta-23-lean/blob/35de178dbbca5700ec884f368ec7849075a296fe/Zeta23Arithmetic/Research/Step4Compression/Continuation/M48HybridNormalization.lean).

## 6. All 16 frozen units

Every row below refers to the same frozen registry denominator. No new standalone control theorem is counted as a qualified frozen unit.

| Unit | Present evidence / disposition |
|---|---|
| S34S.01 | Historical exact-type/axiom/closure/Lean4Lean support pass on 14d21102; current replay unverified. |
| S34S.02 | Conditional actual rebase receiver in RebaseReceivers; current qualification unverified. |
| S34S.03 | Strict-slack support proof in WindowReceivers; current qualification unverified. |
| S34S.04 | Literal definition source audited; proposed independent fixture/consumer uncompiled. |
| S34S.05 | Conditional pointwise receiver in BalancedResidual; current qualification unverified. |
| S34S.06 | Conditional complete-window energy receiver in WindowReceivers; current qualification unverified. |
| S34S.07::gamma | Conditional Gamma-selector receiver exists; current qualification unverified. |
| S34S.07::retained-window | Conditional retained-selector receiver exists; current qualification unverified. |
| S34S.08::relaxed-power | Hybrid body exists; independent actual receipt supply OPEN. |
| S34S.08::balanced-windows | Hybrid body exists; independent small-tolerance population OPEN. |
| S34S.09::balanced-gamma | Hybrid terminal body exists; independently supplied terminal BLOCKED; current replay unverified. |
| S34S.09::balanced-retained | Same boundary with retained selector. |
| S34S.09::power-gamma | Same boundary with relaxed-power supplier and Gamma selector. |
| S34S.09::power-retained | Same boundary with relaxed-power supplier and retained selector. |
| I333.S34SLACK.POWER.C::gamma | Conditional adapter in RebaseReceivers exists; current qualification unverified. |
| I333.S34SLACK.POWER.C::retained-window | Conditional retained adapter exists; current qualification unverified. |

Both mandatory selector alternative groups remain represented. The two versions may share an expected proposition while having different proof dependencies.

The assignment's step4-pr333-s34slack.yml, step4-pr333-worker.yml and expected/s34slack/ExpectedTypes.lean paths are absent at this head. The actual scalar alternate workflow is step4-pr333-alternate.yml/qualify_s34slack_host.sh. Candidate/fixture mappings are recorded in [UNIT_LEDGER.json](UNIT_LEDGER.json); no missing planned path was recreated as a substitute.

## 7. Executed tests and receipts

- Baseline and M50-only patched assembly: normal and optimized Python, **6/6 PASS each**.
- M50-only replay-policy controls: normal and optimized PASS; byte-identical result, stock_lean_checks=0.
- Three-file repair (after active source rebind): normal replay checks with the pinned Lean executable **PASS**, including **5 actual generic Lean checker controls** and 35 repair-binding checks. These are exact-type/axiom checker controls, not M50 proof checks.
- M50-only git diff --check: PASS.
- Two scalar and six quantifier-control theorem roots: local Lean 4.35.0 exit 0.
- Complete M50 imports, isolated real inequality, S34S.04 consumers, full current closure and alternate kernels, and all four terminals: **NOT VERIFIED**.
- No local claim of a final review-tree build: report/fixture packaging occurred through GitHub after the executor went offline.

The current base's [source composition run 48322792001](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48322792001), job 148369593866, passed 17 normal and 17 optimized tests. Its scope is source-only, with proof_acceptance=false. Current alternate, shared, full-replay and paper jobs were queued at the last inspected snapshot. No new qualification workflow was dispatched by this work.

### Historical S34S.01

[Run 48301200896, attempt 1](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48301200896), [job 148293652047](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48301200896/job/148293652047), [artifact 16290879563](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48301200896/artifacts/16290879563).

The downloaded ZIP hash was independently verified:
`8d4f84292d431d9088b04d9b25768ac51e9dfea150fd7624f322cc20ac88b828`.

Its source is head `14d2110269f8391ea99685a623546a272b369e75`, tree `f7fb5c5e70d60e44e99ba1d657e54efd4deb1463`, host Lean 4.33.0-rc2. The exact-type marker passed; axioms are propext, Classical.choice, Quot.sound. The closure receipt records 16,295 declarations and graph digest `b86e8665240a9d2327cd0ab4532b74c5c75ca190e1764f744b4a9b4dfe0327f5`; the separate Lean4Lean log records 15,581 replayed declarations. Graph digest is a receipt value; no new rehash of original compiled objects is asserted.

The top-level receipt still marks some later stages PENDING; the actual closure and alternate evidence resides in separate files. The receipts explicitly retain PROVISIONAL_REPLAY_ONLY and proof_authority=false. Their denominator is one support root, not this 16-unit lane.

## 8. Integration boundary

Apply the three-file repair through the existing arithmetic/composition review process and regenerate its successor seals from the reviewed delta. Historical seals have intentionally not been rewritten. Authenticate the unchanged expected fixtures, compile the five M50 checks/six conclusions, and qualify the matching selector/terminal dependency cuts before promotion.

The immediate mathematical blocker is the independent actual rebased aggregate receipt or, on the balanced route, the small-tolerance fixed-prime complete-window population above. The available receivers, scalar budget margin and logical countermodels do not establish either supplier.

**RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN.**
