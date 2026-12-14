# Narrow second-scale driver review

**Date:** 10 December 2026.  
**Review mode:** read-only source/receipt inspection. No builds, tests, checker executions or cache mutations were performed by this reviewer.  
**Disposition:** the reviewed gates do not expose a material false-pass path for the two generic roots when their stated external source/runtime/cache bindings are retained. The first run failed closed at a generated closure-wrapper layout error. The corrected driver was reviewed statically; its later executions require their own completed receipts. This is not a full supplier or production-stage qualification.

## 1. Versions and exact scope

The initial driver retained by `passA/driver.py` has SHA256
`7df330c9ba44b5a9c5dd2e0819790fd99d42eda81c3f8b002be29f94e00093f8`.
The corrected live driver inspected after the parent repaired the closure wrapper has SHA256
`f56f3afc2c902df491db280e664210e30b8f1bf3ad17ff5946ca1d54da89079f`.

The requested closure roots are exactly:

1. `Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_of_power`.
2. `Zeta23Arithmetic.Research.Step4Compression.S34Slack.eventual_second_scale_lower_critical`.

Both belong to `Zeta23Arithmetic.Research.Step4Compression.S34Slack.OneSidedSecondScale`. The driver does not qualify the four actual arithmetic receivers or the separate price candidate. Their imported arithmetic cones are outside this module's registered closure origins. No original supplier unit is discharged by these two generic conditional lemmas.

## 2. Observed first-run failure was handled correctly

At review time `passA/result.json` records:

- `stock = STOCK_EXACT_PASS` for the two named roots.
- `status = FAILED_OR_BLOCKED`.
- `closure = NOT_RUN`, `fresh_stock_kernel = NOT_RUN`, `repeat = NOT_RUN`, and `alternate = NOT_RUN`.
- `proof_acceptance = false` and `independent_supplier_admitted = false`.

The fixture and candidate compiled, the positive comparator passed, all four inherited negative controls finished with their intended exit-1 rejection, and the new wrong-sign control also finished with its intended exit-1 rejection. The exact consumer then completed its type, universe/binder and allowed-axiom reports. These are retained observations, not reviewer reruns.

`compile-ExportClosure.log` shows a generated source-layout defect: `run_cmd` parsed an `exportClosure` call still awaiting its output string, yielding `String → CommandElabM Unit`, followed by an unexpected string token. It is not a candidate-proof rejection and did not generate a false closure PASS. The parent preserved `passA` and changed the generated wrapper to the central layout:

```lean
run_cmd do
  Step4Closure.exportClosure #[
    ...
  ] "output-path"
```

No candidate or fixture modification is involved in that repair. A later successful result must belong to a new run tag; `passA` must remain failed/partial.

## 3. Exact comparator and intended negative checks

The driver imports the unchanged central `generate_probes.consumer`, `checks.exact_probe`, `checks.check_stock_log`, `checks.check_negative`, and `r2.check_command_result` implementations. The underlying rigid challenge verifies theorem/definition kinds, equal universe arity, rigid universe instantiation, propositional expected type, and exact definitional equality. The added central binder signature comparison distinguishes explicit from implicit outer binders. The kernel also checks `example : expected := @root`.

The log parser requires exactly the named multiset of both exact-type and binder markers, and exactly the requested named axiom reports. The reported axioms must be a subset of `propext`, `Classical.choice`, and `Quot.sound`.

The inherited controls cover positive comparison, wrong proposition, extra hypothesis, implicit binder mismatch, and universe arity mismatch. The supplemental control reverses the final second-scale inequality while retaining the other literal hypotheses.

Negative commands must finish with **exit code 1**, contain their own intended diagnostic, and pass the central rejection parser. Dependency errors and inappropriate pass markers are rejected. Thus a killed or timed-out negative process cannot pass merely because its log happens to contain a diagnostic: its exit code would not be 1. Successful positive commands require exit 0. No negative result is inferred from an arbitrary crash or missing import.

The sign-replacement string is present in the frozen literal fixture inspected here, so the generated wrong-sign control really changes the conclusion. For future general reuse, an explicit `wrong_literal != original_literal` assertion would be prudent, but the inspected fixed fixture makes this a hardening suggestion rather than an observed defect.

## 4. Closure checks and scope restriction

The exporter and `r2.audit_graph` are unchanged central sources. The graph covers type, value, structural and instance references, requires all dependency edges to resolve, rejects duplicate or unrequested nodes, checks each root's exact module and theorem kind, and restricts project origins to the one generic candidate module.

Only the three allowed logical axioms can appear as axiom nodes. The policy also rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, the inherited forbidden closing declarations and archived `Zeta23.RHReference` origins. It requires the actual analytic dependencies `Real.exp_mul`, `Real.rpow_def_of_pos`, `Real.tendsto_exp_atTop`, and `Real.tendsto_log_atTop` to occur in the exported union.

The four-channel audit therefore applies to the actual compiled proof closure of the two generic roots; it is not an import-list audit or a claim that the arithmetic suppliers were inspected. The graph audit will only be completed once a corrected run actually exports and validates it.

## 5. Named stock export versus an alternate checker

The command

```text
leanexport R3Exact -- R3S34Fresh.receiver_0 R3S34Fresh.receiver_1
```

is a genuinely named export. The pinned runtime's `LeanExport.lean` splits module imports and constant names at `--`; `LeanExport.Basic.dumpEnv` dumps each named constant recursively with its dependencies. The driver supplies no option to ignore missing names. The receiving theorems use the independent fixture's literal proposition, with proof term `@actual_root`.

The pinned `LeanChecker.lean` implementation of `--from-export` parses the export, creates an empty Lean environment, and replays its declaration map through the **default Lean kernel**, followed by the quotient-constant checks. The driver's requirement of exit 0 plus `Lean default kernel accepts the solution` guards against both a failed replay and a later quotient-check rejection.

This is a fresh default-kernel replay of a named closed export. It is **not Nanoda, an independent kernel implementation, or the central full alternate-comparator procedure**. The driver correctly leaves `alternate = NOT_RUN`. It also does not claim that a forbidden-axiom negative export was tested through that alternate procedure. Allowed-axiom enforcement here comes from the actual root reports and closure audit, not from pretending the stock kernel rejects arbitrary axioms.

## 6. Fixture independence and source binding

The literal fixture imports Mathlib only and does not import the candidate or use a candidate-local target alias. Both expected declarations are explicitly quantified literal propositions. Its SHA256 is frozen to
`703edd926ddbbf399a568747c6e0ee1f18a8146faad5715d6daa05f33f3c1214`.

For `passA`, I independently read the local Git objects and confirmed:

- Fixture freeze `5910f2e5eb32977a90f491ced3a844f4c4701f43` is an ancestor of recorded source head `cda8ba461c055bd62d8b06ead0b307f1fa9a1cd1`.
- The candidate module is absent at that fixture freeze.
- Both staged fixture and candidate source hashes equal their committed bytes at the recorded source head.
- The recorded source status is clean.
- All reviewed central helpers match their Git bytes at assigned baseline `9f62bf89b4e86adcdfea155c2322859bed000bdd`.

The driver itself checks the fixture hash and bytes at the freeze, records all staged Lean-source hashes, retains source copies, and verifies that the stage sources did not change during the run. Fresh object directories eliminate reuse of an old candidate object. These properties make the inspected source scope concrete and replayable.

There is a **standalone-driver limitation**: it records `source_head`, `source_tree`, and `source_status`, but does not itself require a clean tree, compare the staged candidate bytes to `git show HEAD:path`, or verify freeze ancestry/candidate absence. The manual checks above close that gap for the inspected run only. A future autonomous reuse should enforce those checks, or attach a separate exact source-binding receipt. The repeat comparison binds the exact staged source bytes and logical paths, not necessarily every unrelated file in the repository head.

## 7. Runtime/cache binding and repeat boundary

The driver requires the runtime recheck receipt to report PASS, no errors, 12,770 members, the expected runtime root, and a matching member-manifest hash. It separately checks the compiler binary SHA256 and exact Lean version/commit. The inspected runtime recheck is dated `2026-12-10T01:58:52.319389+00:00` and reports those conditions. I did not repeat its large member authentication.

The cache recheck receipt available during review reports PASS for **37,011 members / 2,180,310,430 bytes**, no errors, at `/tmp/r3-gwin-deps`. Its inventory SHA256 is
`f67e58cc46c192e7af0c5cf13d0dd7cf702754d85a19e9d0d76da4fce8503ef0`.
This is a retained parent-run receipt, not a fresh reviewer computation.

The **cache receipt is not currently a gate or hash-bound input inside this driver**. Only the expected Mathlib entry object's existence is directly checked there. The final package must therefore attach the exact cache inventory/recheck and bind its root to the recorded `LEAN_PATH`; it must not describe the standalone driver as independently authenticating all pinned cached dependencies. Cached-object authentication is also not an independent source rebuild. The state correctly records that rebuild as NOT_RUN.

The same-path repeat checks identical staged source hashes, paths, driver hash, runtime receipt hash, central checker hashes, raw retained object bytes, raw closure bytes, raw named-export bytes, and axiom maps. Both runs must have completed the full narrow stock/exact/closure/fresh-kernel status. This is meaningful narrow repeat evidence. It does not become an independent dependency reconstruction or alternate-checker pass.

## 8. Review conclusion

The generated closure-wrapper error was an actual blocker, correctly preserved as a failed/partial run and repaired without changing the mathematics. The remaining audited gates distinguish intended negative failures, source-only preparation, exact stock checks, full root closure, fresh default-kernel replay, and repeat correctly.

A final success claim should be limited to **these two generic conditional roots**, at the exact retained source bytes, with the external source/runtime/cache bindings attached. It must keep the four actual receivers, price candidate, original supplier obligations, independent dependency rebuild and alternate checker under their separately observed statuses. No RH or supplier admission follows.
