# What the two routes establish

**The arithmetic construction can be shortened on paper while retaining its lower theorems. The independent spectral upper remains open.** The proof of the first claim is [Comparison](Comparison.md). The strongest new local estimate relating the two routes is [LongField](LongField.md). The arithmetic result is a deduction from attributed lemmas and the earlier named mathematical inputs. It does not certify their independent replacement.

## 1. Read the arithmetic argument in order

Fix the progression modulus first, then the auxiliary prime. On a given arithmetic datum, select translated rows greedily and complete one basis. Form its untwisted comparison scalar before choosing any local twist. For a nonintegral norm select the denominator prime with the largest excess over its allowance, then one embedding, then one common twist serving every lift and both evaluation maps. If the norm is integral no local test is necessary. A product formula and the signed height comparison give the weighted upper.

| Result | Scope |
|---|---|
| [Comparison](Comparison.md) | Leading allowance for the number of translated families drops from $2\log b$ to $\log b$, in units of row dimension divided by column dimension. The resulting prime error is at most $(7+o(1))\varphi(Q)x^{-1/2+4\epsilon}$ on specified inputs. |
| [OnePrime](OnePrime.md) | The one-prime argument preserves the same basis and both evaluations. The bounded coefficient becomes $4+3r/k=7+o(1)$ before the small errors. |
| [Ribet](Ribet.md) | A restricted matrix length suffices at the indicated call. The existing proof of that length still uses the deeper comparison and Selmer machinery. |
| [Lower](Lower.md) and [Audit](Audit.md) | Two independent checks of the calculation using more of the older proof. The first retains the old family. The second audits the previous coarse coefficient. Neither check is used to establish a net reduction in Lean code. |

The new rank threshold in Comparison is tailored to the **aggregate** inequality. The selected family may stop short of the stronger original near-spanning threshold. This does not requalify the literal old long theorem for an arbitrary caller. The guarantee about one prime concerns the final local comparison. Constructing the input rows and their previously budgeted index still uses many places.

## 2. Read the independent spectral calculations separately

* [Scale](Scale.md) proves a uniform lower bound of $10^{-36}$ for the smaller eigenvalue of a specific Gram matrix for every $n\ge20\,000$, every $0\le t\le n$ and every $20\le q\le 2.4\cdot10^{12}$. There is **no upper bound on the translation distance**. This chapter also proves precisely why taking $q$ large after fixing $n$ gives an insufficient test.
* [Theta](Theta.md) gives a single positive density that averages the corrected signed ramp to zero and the full central entry to a positive constant. Its tail is small enough to give a good fourth-power sample in every sufficiently late block from $N$ to $\lceil N(8\log N)^{1/4}\rceil$. Section 6 proves the exact rate of the total squared failures on that **same** block. A single success does not control the failures.
* [LongField](LongField.md) transfers either positive-part estimate straight to longStandard and proves the precise growth exponent with all allowed backgrounds. This is a local bound and does not assume the outcome of the arithmetic route. Using that outcome subsequently gives $O_j(\log X)$ for every fixed positive order.
* [Shell](Shell.md) reduces a native upper to two translates at separations within a shrinking interval. [Pair](Pair.md) proves the smaller eigenvalue exceeds $10^{-24}$ for the specified tests for $10\le n\le17\,000\,000\,000$. The integer is the parameter of the vectors. It is not a verified zeta height.
* [Sphere](Sphere.md) gives a continuum of averaged signs on all scales and a pointwise proof for the single central entry through $L=79.1$. The last range also uses a specified zero-density preprint and directed numerical checks. It is not full-matrix positivity.
* [Divisor](Divisor.md) and [Regular](Regular.md) identify two obstacles to positive divisor replacements. One specific linear program has an exact price. A second obstruction applies even if one keeps only prime-power constraints and requires regularity of the weights.

## 3. What remains independent

The shortest test here is [Scale (2)](Scale.md). For arbitrarily large fixed integers $q$, prove $\det A_{q,n}(n)\ge-1$ at arbitrarily late $n$. There is only one two-vector matrix per pair of parameters. At a fixed $q$ this statement is exactly the finite spectral inequality $D_q\le0$. The passing range has a single endpoint $q_*>2.4\cdot10^{12}$. Proving $q_*=\infty$ independently is open.

Another sufficient statement is that arbitrarily late integers $n$ pass every two-vector test of [Shell §1](Shell.md), even with determinant allowance $-1$. A third is a subpower upper on the sum of the weighted positive squared failures in [Theta (5)](Theta.md) on arbitrarily late blocks for each exponent loss. The end of Comparison gives all three **with arithmetic ancestry**. No argument in the independent chapters proves the full upper with its required quantifiers. Averaging a signed function and taking its positive part are different operations.

The fixed quadratic prefix proposal remains false. The one-order and all-fixed-order signed field results use the actual quotient and allow the fitted exponential polynomials. Positive semidefiniteness on the arithmetic route implies the corresponding Schur upper, but it does not supply an independent C-Schur proof. The universal marked local receivers, the stricter separate rank and quotient certificates, and independent verification of the lower geometric inputs have not all been supplied. The arithmetic claim concerns one route through those alternatives.

## 4. Sources and review boundary

Work is pinned to [draft PR 333](https://github.com/HMarcusWH/zeta-23-lean/pull/333), commit [d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101). The credited [upstream development](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) has a [separate published verification](https://mrubinst.github.io/grh-lean-compact-check/). Its verification does not extend to this paper or to new Zeta-23 proof terms. See the [integration notes](../../README.md) for the separate Lean support module. No proof-origin approval, code-size measurement or claim admission is asserted.

Supporting documents are the [lower geometric derivations](../../advances/study/continuation/README.md), [coverage and physical transfer](../../research/README.md) and [Encabulator comparison](../../linkup/Overview.md). The programs check the stated finite claims. The arguments involving limits and theorems are paper mathematics.
