# R3-08 Family003 qualification audit — 10 December 2026

## Result and evidence boundary

**Fresh source authentication succeeded; all six target proof checks remain unexecuted.** The unchanged central source-only qualifier authenticated 2,943 imported upstream modules at the assigned commit. The original patched dependency trees and the authorized Rellich compatibility tree were reconstructed and checked. A fresh exact-source dependency compile stopped at the missing pinned `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum.olean`. The unchanged real sandbox probe also failed with the Bubblewrap `NETLINK_ROUTE` diagnostic. Neither is a mathematical rejection of the external theorem or proof acceptance.

This subtask changed no repository source, fixture, pin, registry, seal, PR head, main branch or scientific disposition. No workflow was dispatched. Full compact receiver preparation, complete dependency acquisition, independent dependency reconstruction, target stock/type/axiom checks, target closure, repeat and alternate checking remain incomplete. The outcome is `BLOCKED_ENVIRONMENT`, with `proof_acceptance=false`, `independent_supplier_admitted=false`, and zero Family003 target proofs checked.

The executor went offline during the first attempt to write this report. After recovery, the entire owned `/tmp/r3-gwin-family003-source` source stage was absent; the logs, manifests, diagnostic receipts and four source snapshots in the persistent workspace survived and were reread and hashed. This report was reconstructed after recovery from those actual saved results. No compiler log has been synthesized and no source rehearsal, download or build was repeated after recovery. The source-stage loss does not erase the earlier recorded source authentication, but that stage is not currently available for further compilation.

## Exact source and live CI snapshot

The audit source is `HMarcusWH/zeta-23-lean@9f62bf89b4e86adcdfea155c2322859bed000bdd`, tree `5065d9c3573765299fa37fc03ae72edc8f6b9a4d`. The observed live PR head had advanced to `832323de1f765f7a8f703ef5ff3e74a9a7a162e9`; the parent audit owns the comparison against the assigned base. No evidence here is transferred automatically to that successor.

| Source head | Workflow | Relevant observation |
|---|---|---|
| Assigned `9f62bf89` | [Paper run 48434334681](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48434334681) | `Verify family003`, job `148768972479`, queued; null step list |
| Assigned `9f62bf89` | [Integrated run 48434334672](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48434334672) | Only returned `source-controls` job `148768972400`, queued |
| Observed successor `832323de` | [Paper run 48439190743](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48439190743) | `Verify family003`, job `148786003130`, queued; null step list |
| Observed successor `832323de` | [Integrated run 48439190668](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48439190668) | Only returned `source-controls` job `148786000236`, queued |

Raw connector responses are retained as `fa0-github.json`, `fa1-github.json`, `fa2-github.json`, `fb0-github.json`, and `fb1-github.json`. These are arrival snapshots, not a claim that queue states remain unchanged indefinitely. No fresh target-proof receipt was available from these snapshots.

## Fresh authentication of 2,943 modules

The actual invocation was the existing `verification/step4-pr333/qualify_family003.py --source-only` from the exact assigned checkout, using a new owned source stage. It exited 0 after 36.67 seconds. The source receipt records `PASS_SOURCE_REHEARSAL_ONLY` and all proof phases `NOT_RUN`.

The reconstruction fetched the pinned original sources, applied their original patches, authenticated their revisions and trees, and checked every imported module's SHA-256. Counts are 2,924 OAI modules, four PrimeNumberTheoremAnd modules and 15 RellichKondrachov modules. The new full receipt is byte-identical to the frozen 572,727-byte upstream manifest:

`3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b`.

| Identity | Value |
|---|---|
| OpenAI source commit | `231fff3d84657fd4e36282e32c099d048bbe6b68` |
| OpenAI source tree | `a5b0bb52896770a26d9f7f02c1e5f78238a4aff7` |
| Original epoch | Lean 4.34.1; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Required replay epoch | Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| PNT revision | `c39a751132c88b6e8080b74c74023fd95b3d8be0` |
| PNT original patched tree | `b7d455a31f9799c7b2b3485f3627f394db356064` |
| PNT patch SHA-256 | `0890432340c0025973bcfe070b634355fa366cc831595f68526e4c73c8903d82` |
| Rellich revision | `70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23` |
| Rellich original patched tree | `bfcc493ea4ec5071682badfba06ea30c0f40c2eb` |
| Rellich original patch SHA-256 | `0c121d8517dfeadc93ef24fe2deb56beec7cb3998e2552dee8f61c780b1408c8` |

The qualifier's inherited `fixture_freeze=2a2fefd7…` identity belongs to S3. It does not give Family003's supplemental fixtures a historically prior freeze. Both Family003 fixture records correctly say `SUPPLEMENTAL_NOT_HISTORICAL_FREEZE`.

## Literal external theorem and six distinct roots

The freshly authenticated `Nonvanishing.lean` source has Git blob `46c67f4000906b1391a471d6e6396ac0da3c16a5`. Its exact relevant statement is:

```lean
theorem OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    _root_.DirichletCharacter.LFunction χ s ≠ 0
```

The full principal-character exception is retained. The source body invokes the actual `SevenEighths.ProbeFinalAssemblyUnconditional.dirichlet_nonzero`. Authenticating that body does not establish its elaborated axiom or proof closure.

| Root | Literal expected definition | R3 target proof status |
|---|---|---|
| `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re` | `Step4Family003Expected.Nonvanishing` | NOT_RUN |
| `Zeta23Arithmetic.Research.Step4Compression.Continuation.primeError_power_tail_of_seven_eighths` | `Step4IntegrationAnalyticExpected.PrimeErrorPowerTail` | NOT_RUN |
| `Step4Family003.linear_selector` | `Step4Family003Expected.LinearSelector` | NOT_RUN |
| `Step4Family003.quadratic_selector` | `Step4Family003Expected.QuadraticSelector` | NOT_RUN |
| `Step4Family003.closed_populations` | `Step4Family003Expected.ClosedPopulations` | NOT_RUN |
| `Step4Family003.restricted_populations` | `Step4Family003Expected.RestrictedPopulations` | NOT_RUN |

The `family003-receiver` scope is exactly the second row, already included in the six-root `family003` scope. It is not a seventh distinct theorem. The two literal fixture SHA-256 values are `0991f74490e9f007be50b02cbb5ee4c5f8df93d7710c7fe4150839ab51b44b33` and `ec102758eaebdcd014314aefd2ffe795096c6bf58516909e9d1f9d8ac84a2b53`.

## Authorized overlays authenticated separately

The original Rellich checkout and original upstream manifest were preserved during the checks. The exact original patched tree was archived into a new owned disposable directory. The existing authenticated transform changed only the three `hs` arguments to `hs.nullMeasurableSet` and reconstructed effective tree `a780227cda98b7cd9fd3cde2ae50677014700aab` exactly. Restrict preimage/postimage blobs are `5d1561eda43a34a2e94485162972c0ad6a92a0c1` and `e52ca377ed6b7e5eee69f597e13e8bf3956573ac`. The original tree was checked again afterward. This fresh result is source/tree authentication, not another compilation of Restrict.

The existing CountByIntegralChi transform was applied only to a copied exact preimage, obtaining the required postimage. Blobs are `924cc5c863b9429d18c53faf2ddb99bf66010592` and `89f83e0de1709632b549775a3f67406629475327`. It inserts the two authorized `change` statements exposing pointwise products. The protected source was not edited. A complete compact receiver stage was not prepared, so this is not represented as a valid full-stage effective receipt.

No additional compatibility overlay or package pin was introduced. Historical narrow Restrict compilation remains historical and checks zero Family003 target proofs.

## Actual dependency and sandbox blockers

A fresh direct compiler diagnostic used the exact authenticated source `OAI.NumberTheory.DirichletL.Arithmetic.EisensteinCoordinates`, blob `e18a6cfb7b94e2cbd69ac7c54f913774123470da`, SHA-256 `e3699b0164e7d25f292cfa429ee3ec9c0ab0cf4444cffc705ca57493ff006b13`. Lean reported version 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; executable SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`.

The diagnostic exited 1 before body elaboration because `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum.olean` did not exist in the observed pinned cache. No object was produced. Its exact command, controlled `LEAN_PATH`, compiler identity, source identity and raw error are in `dependency-probe.json` and `dependency-probe.log`. This direct dependency diagnostic is separate from the central stock qualifier and supplies no target-root qualification.

The header census of that pinned Mathlib snapshot found 275 direct Mathlib imports from the authenticated external cone; their transitive closure contains 3,863 Mathlib modules, with no missing source files and 3,172 missing cached objects. The GaussSum header closure contains 2,635 modules and 1,944 missing objects. These counts describe the observed pre-outage cache snapshot. They are import-header metadata, not type/value/structural/instance proof-dependency graphs. Older R2 counts and later cache restoration do not change this saved snapshot.

The exact pinned `checker-preflight.sh` was extracted without modification and its documented `--probe-only` sandbox arm executed. It exited 1 with:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

No sandbox pass marker was produced. The positive and forbidden-axiom checker probes were not reached, and no alternate target proof ran. The sandbox requirement was not bypassed.

The source-only acquisition was kept below an owned 256 MiB budget and used 85,578,562 bytes at the recorded snapshot. Remaining physical workspace capacity was 126,861,312 bytes; remaining `/tmp` capacity was 1,899,986,944 bytes. Full missing-object acquisition size was not established and no claim of adequate full-build capacity is made. These resource values precede the outage; recovery subsequently cleared the temporary stage. No other workspace or shared cache was modified or removed by this subtask.

Fresh existing Python controls passed: eight Family003 tests and 25 analytic checker tests in both normal and optimized Python, 66 successful executions. These checker controls do not substitute for the unrun Lean positive and negative controls.

## Receiving mathematics retained

The actual contour receiver retains its `SevenEighthsNonvanishing` premise and the line `43/48`, giving tail exponent `5/48`. Its deterministic linear clock has margin `24*(5/48)-2=1/2`. The quadratic receiver substitutes `T²/24`, requires sufficiently large `T≥24`, preserves the same arithmetic pair and the original coefficient interval `0≤A≤exp(T)`, and ends at the prescribed point `T²`. Neither is the parameter-dependent M51 Gamma clock.

The centered character formula remains restricted to `M=18480`, `AllowedPrime d`, and `x≥1`. It retains the actual logarithmic-derivative centering, the normalized vertical integral at `1/16`, and the complete signed occurrence series. No extension to general moduli or weakening of residual terms is claimed.

The receiving S1 ranges remain closed: `κ≥19/16` for the `5/48` tail and `κ≥9/8` for the closed `1/8` tail. S2 remains strict: `43/48<β<1` or `7/8<β<1`. The fixed multiplicative constant cannot be silently removed at a coefficient-one equality endpoint. Full small-tolerance S1/S2 conclusions retain additional arithmetic hypotheses.

## Smallest remaining qualification task

Reconstruct the authenticated compact receiver stage and upstream source stage, and acquire the pinned dependency objects, including GaussSum, without changing the existing source lock or overlay scope. Then execute the existing `family003-receiver` scope for the conditional receiver and the six-root `family003` scope for the external proof and compositions, preserving their overlap. A working unchanged sandbox preflight and independent dependency reconstruction remain required for full qualification even after stock compilation succeeds. No duplicate broad workflow was launched while the observed hosted runs were queued.

Sources: [pinned analytic guide](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/verification/step4-pr333/integration-20261209/analytic/README.md), [pinned upstream declaration](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean), [upstream scope documentation](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/003.md), [actual contour receiver](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorContourShift.lean), [actual closed endpoint](https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorClosedEndpoint.lean).
