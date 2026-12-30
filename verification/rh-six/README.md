# Verify seven RH endpoints on main

The [combined workflow](../../.github/workflows/rh-six-main.yml) runs all seven endpoints at one source revision by default. It retains the `rh-six-main.yml` filename and a six-route option. The [native Step 4 guide](../native-tensor-step4/README.md) describes the seventh endpoint and its earlier checks.

## Seven-route evidence

[Run 52383057227](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52383057227) completed on 29 December 2026 UTC at [`f2df1d93`](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81). All seven endpoints passed Lean and Nanoda. Project admission remains pending. With Python 3.12, run the following command from the repository root.

```sh
python3 -B verification/rh-six/verify_seven.py
```

The [original summary ZIP](archive/52383057227/summary.zip) has SHA-256 `5c149f5a562bac85a655135340b7d84c92c000dd15fa2ebb2d1f3951c0dad598`. The [offline verifier](verify_seven.py) checks this digest, matches the five pairs of object hashes, checks both tensor bundles and reconstructs the [index](archive/52383057227/index.json) from twelve job receipts. It needs no Lean installation. Use a fresh workflow run to validate another commit.

## Historical six-route evidence

[Run 51996539046](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046) finished on 27 December 2026 UTC. Lean and Nanoda accepted six declarations of Mathlib’s `RiemannHypothesis`. Each declaration has no premises and uses only `propext`, `Classical.choice` and `Quot.sound`. The [proof guide](../../PROOFS.md#six-checked-endpoints) explains which arguments share arithmetic. Manual admission of RH, C1 and Step 4 remains open.

## Check the archived run offline

From the repository root with Python 3.12, run

```sh
python3 -B verification/rh-six/verify_archive.py
```

The [original GitHub artifact](archive/51996539046/summary.zip) contains the [index](archive/51996539046/index.json) and eleven job ZIPs. Its SHA-256 is `93c9827d9a48d13a1f386b430279144b96ed80263093ad411b9033a3c1007cb0`. The validator checks those bytes, reconstructs the six rows from the job receipts and checks the staged inputs and logs. A successful check prints each theorem name. The archive retains digests of the kernel exports and compiled objects. Rebuilding those objects requires a fresh run.

| Recorded item | Identity |
| --- | --- |
| Proof source | [`c60de92bdcee566dcf9436fc26fecb2dc8ed09ad`](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad) |
| Git tree | `b85e60d623a9e3172e33091a1738de678e2677da` |
| Original workflow and scripts | [`c0ce5052ef5ebfc37addd8861baa345b8ad8d19a`](https://github.com/HMarcusWH/zeta-23-lean/blob/c0ce5052ef5ebfc37addd8861baa345b8ad8d19a/.github/workflows/rh-six-main.yml) |
| GitHub artifact | [17944485908](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/artifacts/17944485908), attempt 1 |

The historical workflow recorded matching object hashes for all five pairs. The current [summary checker](summary.py) requires a match. The [archive validator](verify_archive.py) applies that check to the original records without changing them.

## Run the kernels on main

Open [Seven RH endpoints on main · Lean and Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/workflows/rh-six-main.yml), select **Run workflow**, choose **main** and select **seven** or **six**. With GitHub CLI, use

```sh
gh workflow run rh-six-main.yml --repo HMarcusWH/zeta-23-lean --ref main -f endpoints=seven
```

The [workflow](../../.github/workflows/rh-six-main.yml) takes the event commit. A push to `main` that changes this workflow can also opt into the seven-route run with a standalone `[verify-seven]` line in the commit message. Pull requests run controls only. It reads the tree from that checkout, verifies both throughout the run and cross-checks the tree with GitHub before publishing a summary. Rerunning a job retains the original event commit. Dispatch a new run to check later changes to main. The dependency revisions stay pinned.

| Routes | What the jobs check |
| --- | --- |
| Strict compact/Perron, compact windows, compact displacement, native windows and native displacement | Each has two clean builds on Lean 4.35.0 with [Mathlib `56a00585`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). One runs the type and axiom checks and `leanchecker --fresh`. The other compares the proof export against an isolated Mathlib statement with Nanoda and Lean. The two endpoint `.olean` SHA-256 values must agree. |
| Tensor comparison | One job builds the [local tensor source](../../research/S5Transfer/README.md) with Lean 4.34.1 and [Mathlib `d13f23b7`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The Lean 4.36.0 judge runs Nanoda, Lean default and Lean paranoid on the same export. Its object digest must match the tensor build record. |
| Native Step 4, seven-route selection only | One clean Lean 4.34.1 job compiles S5 first, then C1 and the generated pair. The [reader](../native-tensor-step4/verify_archive.py) reconstructs the staged source hashes, module records, three dependency traces and all kernel verdicts. The seventh endpoint is `Zeta23.NativeTensor.throughGeneratedPair`. |

The [five-route stage](five/main.py) applies 22 committed compatibility replacements and checks that none replaces an endpoint. The [tensor stage](tensor/verify.py) uses the [source lock](../../research/S5Transfer/sources.json) and [port rules](../../research/S5Transfer/port.json). In the archived run, 38 of the 1,016 tensor build inputs had Mathlib import changes only. The comparison challenge uses a placeholder to state the independent target. The solution export must supply the actual proof and pass the axiom audit.

For **All seven routes · Lean and Nanoda**, the `rh-seven-summary` artifact contains the `zeta23.rh-seven.summary.v1` index and twelve job ZIPs. Five paired routes must match on the compiled object. Each tensor route must supply its own checked object. The native job must show zero project cache hits and the same three approved kernel verdicts. For **All six routes · Lean and Nanoda**, expect eleven ZIPs and the original `zeta23.rh-six.summary.v2` index.

Download the summary artifact. Check its source, run and attempt before citing it. GitHub retains the uploaded artifacts for up to 90 days. Preserve the original ZIP and index together when archiving another run.

## Test the harness

```sh
python3 -B -m unittest discover -s verification/rh-six -v
python3 -O -B -m unittest discover -s verification/rh-six
```

Pull requests that change this workflow or its verification directory check the archive, rejection controls and staging. Full kernel runs use the manual trigger. The controls include mismatched objects, missing evidence, altered source identity and inconsistent kernel verdicts.
