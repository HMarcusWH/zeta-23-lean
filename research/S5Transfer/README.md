# Order-one S5 in one checkout

[`Zeta23.S5Transfer.tensor_rh : RiemannHypothesis`](S5Transfer/Tensor.lean) is the OpenAI tensor route among the [first six checked endpoints](../../PROOFS.md#six-checked-endpoints). All six passed Lean and Nanoda at [`c60de92b`](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad). The [order-one S5 bounds](S5Transfer/Closed.lean) follow from this RH theorem in the separate full build.

For the [seventh endpoint](../../PROOFS.md#native-tensor-step-4), use [NativeTensorStep4](../NativeTensorStep4/README.md). It shares the arithmetic sources and port in this directory. It obtains S5 and C1 independently of each other without first proving RH. Only C1 feeds the generated-pair theorem. The [separate receipts](../../verification/native-tensor-step4/README.md) identify that build.

## Tensor RH verification on 27 December 2026

The [combined tensor job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673854) used Lean 4.34.1 to build 1,015 OpenAI modules and `S5Transfer.Tensor`. It exported the Mathlib statement separately from the solution. The Lean 4.36.0 comparator recorded acceptance by Lean default, Lean paranoid and Nanoda. Its controls rejected a different statement, an extra axiom and a tampered proof. See the [archived index](../../verification/rh-six/archive/51996539046/index.json) under `tensor` and the [six-route verification guide](../../verification/rh-six/README.md).

To reproduce the RH theorem alone, use the [tensor build](#tensor-rh-only). To include the native suppliers and the conditional final-moment theorem, use the [full S5 build](#full-s5-build). For [other research variants](../../PROOFS.md#research-variants), follow their own evidence records.

This directory contains a standalone Lean build, a [research note](S5-Transfer.pdf) with [source](S5-Transfer.tex), and a finite [Encabulator and OPICA replay](replay/verify.py). All project-specific proof and replay sources live in Zeta23. The commands below run offline. They use no Git, Lake, package installation, submodules or external checkouts of the tensor and Encabulator projects.

This directory implements the reproduction option in [Round 8, §8](../round8-native-20261214/specification/BUILD.md). It keeps the original Zeta23 toolchain, sources, receipts and claim registry intact. The proof uses OpenAI's tensor arithmetic. The independence claim is limited to avoiding the inherited Alpöge–Claude arithmetic route. No new proof of RH by deducing it from S5 is claimed.

## Verified scope on 26 December 2026

Lean 4.34.1 checked **the tensor RH theorem and both native order-one S5 targets without hypotheses** at [source commit `9b8e3bf5`](https://github.com/HMarcusWH/zeta-23-lean/tree/9b8e3bf5a7111ec0c03d9b7f2b3a90f2be694788/research/S5Transfer). All 1,397 project modules compiled in the incremental source build. The final consumer reports only `propext`, `Classical.choice` and `Quot.sound`. The separate final-moment result has an explicit analytic premise. This run does not change manual admission for the historical release.

The [verification results](verification/result.json) give the source tree, toolchain, command templates, lock digest and axiom lists. [Module records](verification/modules.json.gz) include the staged source digest, exit code, diagnostics and artifact digests for every compiled module. The records describe the successful compilations after compatibility fixes. The project object files are excluded from the repository.

After that build, all seven transfer modules were recompiled in a new directory using only the already compiled Zeta23 and tensor dependencies and the standard runtime. Their Lean object files and compiler logs were byte-identical to the first successful build. See the [final consumer output](verification/Check.txt) and [finite check output](verification/finite.txt).

The [archive commit](https://github.com/HMarcusWH/zeta-23-lean/tree/b22fb725c4956d3a2bf23e2f3bd744fbfbc0ff0f/research/S5Transfer/verification) added the records after the proof build. Run this command from the root of a revision containing those records, such as the current checkout. It compares the saved reports with the locked sources without running Lean.

```sh
python3 -I -B research/S5Transfer/verify_receipt.py
```

## What to check

| File | Statement or check |
| --- | --- |
| [Tensor.lean](S5Transfer/Tensor.lean) | Uses four local theorems to rule out frequent excess and then specializes the critical line statement to Mathlib's `RiemannHypothesis`. |
| [OrderOne.lean](S5Transfer/OrderOne.lean) | Starting from zero displacement, obtains an explicit order-one upper bound and both simultaneous inequalities for all sufficiently large horizons at any fixed positive order. |
| [Closed.lean](S5Transfer/Closed.lean) | Applies Zeta23's zero-displacement equivalence and supplies `S5Abs 1`, `S5Contract 1 0` and both existential [native targets](../../Zeta23/Step4Compression/Native/S5/Targets.lean). |
| [Moments.lean](S5Transfer/Moments.lean) | Defines the signed final moments, proves kernel and residue estimates, then deduces equation (10) from RH, summability and `Expansion`. |
| [MomentLink.lean](S5Transfer/MomentLink.lean) | Supplies the zero-weight summability theorem from the in-tree Weil development. |
| [Check.lean](S5Transfer/Check.lean) | Checks the native types, unfolds the two cofinal bounds and reports transitive axioms. The last theorem has type `Expansion → Equation10`. |

The comparison fixes the digit prime, scale parameters, automorphism, and prices before choosing the admissibility constant. The upper bound gives a cap $B$. The lower bound supplies a witness of gain at least $B+1$ on the same eventual set of scales. At any scale with excess these inequalities contradict one another. The formal proof uses the actual upstream definitions. It does not identify those scales with the printed theta bands or import the upstream terminal theorem.

The logical direction in Lean is **tensor comparison → RH → zero displacement → S5**. No assumption about the contour remainder enters the native S5 theorems. In the separate moment argument, **the uniform expansion in equation (6) is still a paper step**. Its error has a fixed exponent saving uniform in the final block. Checking the conditional theorem or finitely many moments does not establish that expansion.

## Run offline

From the repository root, use Python 3.11 or later with the standard library. The source and replay checks need neither Lean nor Mathlib.

```sh
S5=research/S5Transfer
python3 -I -B "$S5/test_build.py"
python3 -I -B "$S5/build.py" sources
python3 -I -B "$S5/build.py" replay
python3 -I -B "$S5/build.py" reconstruct
```

The replay checks the stored certificates. The reconstruction command starts in a temporary directory with only the locked solver, OPICA and input files. It generates all nine evidence files from scratch and compares each byte digest to the lock.

For compilation, supply a local Linux Lean 4.34.1 distribution at `LEAN_HOME` and prebuilt Mathlib at `MATHLIB_HOME`. These standard tools and libraries are prerequisites. The compiler must be the actual binary in `bin/lean`. Mathlib must have its manifest, sources, `.lake/build/lib/lean/Mathlib.olean` and built dependencies under `.lake/packages` or alongside Mathlib in a Lake packages directory. The precise commits are in [sources.json](sources.json). The root Zeta23 toolchain is a different version.

### Tensor RH only

Use a new output path. The builder checks the full source inventory before selecting the imports needed for `tensor_rh`.

```sh
python3 -I -B research/S5Transfer/build.py tensor \
  --lean-home "$LEAN_HOME" --mathlib "$MATHLIB_HOME" \
  --out /tmp/zeta23-tensor-rh --jobs 3
```

Expect `success.json` to record task `tensor`, root `S5Transfer.Tensor` and count `1016`. The 1,015 upstream modules and the local comparison suffice for this stage. Inspect `logs/S5Transfer.Tensor.log` for the three axiom reports, including the one for `tensor_rh`.

### Full S5 build

This command compiles all 1,397 modules in a separate directory. It does not depend on a previous run of the smaller target.

```sh
python3 -I -B research/S5Transfer/build.py full \
  --lean-home "$LEAN_HOME" --mathlib "$MATHLIB_HOME" \
  --out /tmp/zeta23-s5-full --jobs 3
```

Check `success.json` for task `full`, root `S5Transfer.Check` and count `1397`. Inspect `logs/S5Transfer.Check.log` for the eight axiom reports. Always choose a new output directory. Set `--jobs 1` for machines with limited memory. Replace `full` with `moments`, `native`, `tensor` or `suppliers` to check a smaller root. The full command also includes [CheckMoments.lean](S5Transfer/CheckMoments.lean). Each mode verifies only its own scope.

The builder stages the locked sources and applies the exact compatibility edits listed in [port.json](port.json) only in the output directory. In the tensor subtree it checks that only Mathlib import lines change. The historical Zeta23 edits include renamed lemmas, explicit measurability witnesses and type annotations. Its search path starts with an empty project object directory. It records compiler invocations, source, object and log digests, exit codes and root axiom lists in `modules.jsonl`. A successful build writes `success.json`. Check the task name and lock digest before using a receipt. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The source inventory, the compiler run and the project's historical admission process are separate checks.

## Provenance

* Zeta23 base `cabedaba3501a3aabae2c39324dec284e6f44c65`. The 375 selected project modules and the OPICA code are used directly from this checkout.
* OpenAI math `0a7d702ba75db81ba09de7600adeefcd637588c1`. The [OAI](OAI) subtree contains 1,015 original Lean modules and its [Apache 2.0 license](OAI/LICENSE). The local comparison adapts the argument in `Comparison/CriticalLine.lean`. The original comparison terminal, `Main` and `FormalConjectures` are excluded. The [ERH](../round8-native-20261214/specification/sources/ERH.pdf) and [ACH](../round8-native-20261214/specification/sources/ACH.pdf) papers are already in this repository.
* Riemann-Encabulator-2 `d82dd20609d5e47e27e48c5f14e6cf6b3fd72994` supplies the exact finite solvers and checkers under [replay](replay), with [license](replay/LICENSE) and [notice](replay/NOTICE). The replay checks the paper dependency graph and finite evidence. It does not validate analytic limits or certify the Lean proof.
