# Can a single signed scalar close the spectral route?

**13 December 2026. Research result. RH, C1 and the independent spectral upper are open.** The direct mesh test fails on the actual source. We obtained two ways to control approximation error at unbounded lengths. Both leave a signed value to bound. The finite computations implement the second method.

## The exact target

Use $L=n^2$, $K=\lfloor L/\log L\rfloor$ and $0\le j<n$. For $f_j=D^j(D^2-1/4)\sin^{2K}(\pi t/L)$ extended by zero from $[0,L]$, write $u_j=W_L(f_j,f_j)$. Under the [one-sided reduction](Scalar.md) it suffices to show
$$
 \#\{j<n:u_j<-3L/8\}\le\lfloor\sqrt n\rfloor
 \quad\text{for arbitrarily large integers }n.
$$
The constant here is just one choice. Any common subexponential allowance at least one suffices. No lower bound on spacing or assumption of a rightmost zero enters the paper reduction.

For the fully specified finite sums $S_j$ in [Contour §1](contour/Contour.md), let $V_L$ be the $(1+\lfloor\sqrt n\rfloor)$-th largest of $\max(0,S_j)$. The paper argument gives $\log(1+V_L)/L\to\sup_\rho|\Re\rho-1/2|$ over nontrivial zeta zeros. It remains to show that this rate is zero, even along a subsequence. Here the allowance may differ from $3L/8$ because the remaining term in $u_j$ is $O(L)$. A bound on the absolute sum of individual sample costs can lose an exponential factor.

## What the runs establish

| Study | Finding |
|---|---|
| [Independent causal source](source/Source.md) | At $L=49/4$ all 81 physical entries overlap. The independent computation uses integer shifts through 208,981. The constant probe detects the pole reversal that the five derivatives miss. |
| [Finite dual tests](mesh/Mesh.md) | All 60 complete solves require the full inverse for this penalty. In all 60 reduced solves the same observations allow different outputs. Both five-cell upper bounds on $2Z_0$ are below $-0.06$ while its true value exceeds $-0.001$. The failure persists at 48 cells. |
| [Correction by paired residuals](Transfer.md) | For all sufficiently large $L$, two full-space least-residual problems with $O(L^{9/8}/\log L)$ coefficients per trial suffice for absolute error below $e^{-K}$ in $Z_j$. This is an existence and size estimate. |
| [Contour sum](contour/Contour.md) | A different construction needs $O(L^{9/8})$ sample locations for error $o(1)$. The calibrated sum contains all five independent source enclosures. At $n=4,5,6,7,8,10,12,16,20$, all 88 tested orders satisfy $u_j\ge-3L/8$. Evaluation uses no verified zero height or list of prime powers. |
| [Absolute norm costs](analytic/Analysis.md) and [boundary recurrences](operator/Native.md) | Restricted approximations encounter explicit obstructions. Unrestricted recurrences can conceal growing terms. Small residual norm alone does not ensure the required signed estimate. |
| [Short support and comparison spectra](audit/Audit.md) | The paper identifies a height transition for a specified class of weighted spectra. The [rational check](audit/checked.txt) illustrates two synthetic quartets only. No counterexample for zeta is implied. |

The auxiliary Lean module `Zeta23/Step4Compression/Native/ScalarDual.lean` proves conditional Hilbert space, finite cancellation, counting and cofinal transfer results. Identification with the zeta source, the analytic block estimate and the construction of cofinal certificates remain separate obligations.

## Reproduction

Use a clean checkout of [Encabulator PR 20 at bdcc87b](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884), Python 3.12 with SymPy 1.14, Node 24, Git, Bash and standard comparison utilities. Run from this directory.

```bash
bash replay.sh /path/to/Encabulator --full
bash replay.sh /path/to/Encabulator --quick
```

The full run recreates all ten [interval records](contour/samples.txt). The quick run recalculates only the calibration point and uses the committed square-length records. Both modes rebuild the source, verify the two polynomial identities from the one-sided lemma, run the quartet illustration, reconstruct the LPs and compare the [grid records](mesh/records/summary.json) and [signed scores](contour/upper.txt). They compare the full proof directories too when those are present in the evidence archive.

The 120 mesh LPs and nine simplex maxima are each checked in Node and in Python with and without optimization. This gives 387 acceptances and 447 altered-goal rejections across the three modes. These counts exclude the polynomial checks. The LP replays certify rational optimization on the stated inputs. The analytic input enclosures, convergence arguments and the deductions involving zeta require separate review. No Rust replay or proof of the unbounded signed upper is claimed.
