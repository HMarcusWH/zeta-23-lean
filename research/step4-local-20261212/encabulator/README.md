# Using the Encabulator on the independent upper

The independent upper remains **open**. The most useful result here is a proof of positivity for the full compact Weil form on a bounded interval. The other results separate which parts of the strategy can be handled by finite exact arithmetic.

## Which tests are covered?

Let $L$ be support length in the log variable. The centered Fourier modes are numbered from $-K$ to $K$. The bounds below are for real lengths. They rely on [Platt and Trudgian's finite verification](https://arxiv.org/pdf/2004.09765#page=2) and the explicit formula. They do not use the arithmetic construction from the separate route.

| Range | Tests | Argument |
|---|---|---|
| $0<L\le5.87$ | Every compact smooth test and every Fourier cutoff | [Compact filter and 2,048 weighted rows](filter/Filter.md#8-removing-the-cutoff-on-short-intervals) |
| $0<L\le16$ | Every vector, $K\le500\,000$ | [Rational filter, wide region](filter/Filter.md) |
| $0<L\le40$ | Every vector, $K\le16$ | [Rational filter, long region](filter/Filter.md) |
| $12<L\le620$ | One nine-index direction per admissible stride | [Vanishing moments](weil/Stencil.md) |

In particular the [criterion with $K=\lfloor L/4\rfloor$](../linkup/Matrix.md) reaches $L=40$. It requires positive definiteness at arbitrarily large lengths. The two filters show exactly where the verified height enters. Section 9 of the [filter proof](filter/Filter.md) gives a general implication from a hypothetical higher verification. It supplies no new zero verification.

The [oscillation argument](ramp/Oscillation.md) gives a different target. At arbitrarily late windows it suffices to bound the number of sign alternations of a specified **smoothed** ramp by five times the log interval length. The finite check concerns the **raw** ramp, whose first negative integer sample is 21,319. It extends direct moment enclosures through the fifth power window, allowing sign crossings. The [earlier analytic moment bounds](../linkup/Quarter.md) go farther. Neither calculation proves the new sign-count bound.

On the [integer comparison](products/Products.md), retaining integer bases and observing one weighted factorial in addition to the ordinary factorials bounds the loss in the relaxed logarithmic objective by $O(n^{4/3})$. The corresponding comparison at arbitrarily large indices still needs a proof.

## What was checked

The [Encabulator version](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/e4eb516643ceeae2cd2cce9cced053bfd22baafe) is the inspected head of [PR 20](https://github.com/HMarcusWH/Riemann-Encabulator-2/pull/20). It already contains the planner and verification machinery. Its canonical source checker supplies just $L=49/4$, $K=4$.

* The filter program verifies interval constants and runs two rational budget problems plus 86 blocks for the Schur bound. For each of the 88 programs, the Node planner receives the problem and the replayers receive an independently constructed goal. Node and both regular and optimized Python accept each certificate and reject its changed goal.
* The stencil program checks all 19 source intervals for the nine-dimensional example and the resulting Rayleigh bounds. The products program checks 349 integer product pairs, 297 perturbations, 401 rational certificates, 401 corrupted multipliers and 50 direct optimizations.
* The ramp program checks the original intervals and the mixed-sign extension with integer and rational operations. The companion scripts do not extend the built-in source profile.

The analytic arguments are paper proofs. The replays check finite arithmetic only. There is no Lean theorem for these extensions or Rust verifier receipt here.

## Reproduction

Use an unmodified Git checkout of the Encabulator at the revision above. The commands below run from the directory containing this file with Python 3.12 and Node 24. Write the generated records outside the source tree to preserve the inventory. No dependency installation was needed for these four commands.

~~~sh
E=/absolute/path/to/Riemann-Encabulator-2
test "$(git -C "$E" rev-parse HEAD)" = e4eb516643ceeae2cd2cce9cced053bfd22baafe
python3 -B filter/run.py "$E" "$(mktemp -d)"
python3 -IB weil/verify_stencil.py --repo "$E"
python3 -B ramp/checks.py --analysis "$E/companions/discovery/analysis"
node products/checks.mjs "$E"
~~~

The parent [research index](../README.md) has the 54 earlier checks, source policy and two separate Lean modules. Neither module depends on this comparison.
