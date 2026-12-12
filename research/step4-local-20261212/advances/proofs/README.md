# What the eleven paths still need

**Zeta-23 · Step 4 research report · 12 December 2026**

The most consequential unresolved estimate is an upper bound on one signed arithmetic quantity. [Peak](Peak.md) selects the interval using finite prime sums. [Comparison](Comparison.md) computes exactly what two determinant estimates would have to pay on a degree in that interval. [Short](Short.md) gives a separate route using only inert primes. Each route still needs a genuine upper bound. **RH and the unbounded whole-slice C1 condition remain open in this work.**

## What changed

**A test inside a shrinking prime interval.** For a fixed allowed prime $d$, the maximum $B_X$ of $32\lceil2\log X\rceil+1$ explicitly smoothed absolute discrepancies satisfies
$$
 \lim_{X\to\infty}\frac{\log(\sqrt X+B_X)}{\log X}=\Theta_d.
$$
Here $\Theta_d$ is the right edge of sites at which the two families of zeros have unequal multiplicities. Only primes between $X$ and $X(1+\exp(-\sqrt{\log\log X}))$ enter. The proof isolates one fixed site at a time, even when the supremum is unattained. The absolute-value test needs no sign condition. Bounds from averaging over varying conductors alone leave an all-height condition on a fixed conductor.

**One geometric comparison.** Once $d$ is fixed, each search on $[Y,Y^{3/2}]$ chooses a point $z$ without evaluating the unknown center. A whole interval of length at least $z^{3/4}/5$ admits common weights and a common level. The column degree can be chosen inside that interval. Under the lower geometric hypotheses, the computed cost $m\cdot\mathrm{remainder}/(fa)$ would be at most $5\cdot10^9\log b$ on the alternative scale. What is missing is proof of the required lower inputs for even one admissible choice on arbitrarily late searches.

**A smaller native test.** On a selected pair of disjoint intervals within a complete shell, the contribution of shared prime divisors is negligible relative to the product of the interval charges if the zero displacement is positive. [Native §8](Native.md) makes the remaining discrepancy explicit. A bound on its size that rules out positive displacement has yet to be found.

**Two different finite Weil results.** [WeilWindow](WeilWindow.md) gives the physical bound $e^{-40001}$ at every cutoff for $0<L\le17/4$. [Weil](Weil.md) gives strict odd vectors a lower bound of $-0.00241$ times their squared norm at one common aperture in $[383,383+10^{-8}]$. This witnesses the Journal's relaxed C1 condition through $n=381$. The latter result uses published finite-height, zero-density and zero-free inequalities. The earlier tier through $n=358$ needs only the finite-height theorem among those inputs. These two ranges address different statements. Neither gives arbitrarily large apertures with the required lower bound.

## Route ledger

| Path | Result in this volume | What remains for the target |
|---|---|---|
| S1-N2 | [Prime §§2–5](Prime.md) proves a maximal mean square and separates the exact selected and rich predicates. | Obtain the all-height estimate on the required fixed primes. Moving-conductor estimates alone cannot do this. |
| S2 | [Short](Short.md) gives a shrinking interval test. [Peak](Peak.md) gives a one-sided alternative with a real-site sign condition. | Bound the actual local discrepancies or the selected arithmetic comparison for every tolerance and height request. |
| S3 | [Mass](Mass.md) derives the unitary mass ratio and packet factor. [Unfolding](Unfolding.md) and [Sieve](Sieve.md) give the global passages on stated inputs. | Local Bessel and Schur systems, frame counts, geometric link invariant, pair budget and actual range identifications. |
| S4 | [Marked](Marked.md) derives CM and split transfer calculations. [Vacuum](Vacuum.md) derives ordinary jet estimates on the given model. | CM normalization, the standard vacuum, integral comparison, full joint data and seesaw. |
| S4.Q | [Periods](Periods.md) gives the tested denominator and mixed determinant comparison. | Actual tables, vanishing, nonzero common periods, completed basis and compatible twists. |
| S34 | [Descent §16](Descent.md) maps 37 specialist declarations. [Periods](Periods.md) handles cup and balanced-row deductions. | Five conditional reductions and three upstream inputs in that chapter, plus integral lifts, automorphic attachment and patching. |
| S34+ | [Comparison](Comparison.md) computes the averaged local cost and exact change-of-twist correction. | Establish the forward and reciprocal estimates with controlled discrepancy. The full aggregate statement has its own quantifiers. |
| S34+.S | [Peak §§1–4](Peak.md) constructs integral scales and permits a single favorable degree on each of a cofinal set of searches. | Obtain the signed price there. Universal certificates require additional work. |
| GWIN | [Earlier selector](../study/continuation/GWIN.md) applies throughout the new interval and gives the needed late-time error. | The early-time estimate is independent of this step. No new Lean certification. |
| S5 | [Native](Native.md) narrows the correlation test. The [earlier signed field](../study/continuation/S5.md) retains the full exponent. | Establish contraction of the actual retained sum or prove an independent sufficient exclusion. |
| S5.P | [Native §§3–8](Native.md) gives a saving on narrow bands, a same-shell rectangle and a finite divisor comparator. | Prove the required discrepancy on actual labels. The earlier fixed quadratic proposal is false. |

## Strict slices and formal status

[WeilIndex](WeilIndex.md) counts negative directions on each strict parity slice and determines their ordered exponential rates. [WeilInterpolation](WeilInterpolation.md) gives exact interpolation at any fixed finite list of sites with leakage decaying faster than every fixed exponential as the aperture grows. The construction depends on the zero set. Knowing how an off-line quartet would be detected does not exclude it.

[SchurLocal](SchurLocal.md) permits fixed-width blocks on the original cubic-root nodes. Under a hypothetical unattained positive supremum every fixed positive width detects both signs. With attainment, sufficiently wide fixed blocks contain a positive proportion of violations. The upper bound for the actual Schur loss remains open. The separate A-X and B-Y conditions, full R002 taper with cross terms, continuous contact including its complement, and R004 limiting comparison retain the restrictions in the earlier AB, Taper and Prolate chapters.

The [pinned registry](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/CLAIM_REGISTRY.json) lists C_RH, R001_PRIME_UPPER, R002_WINDOWED_VISIBILITY and R003_COFINAL_CANONICAL_ARITHMETIC_CERTIFICATES as open. The estimates here do not close these claims, the separate contact and tie problems, or the formal admission checks. No change was made to that registry or to the repository.

These are research drafts on [PR 333 at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101). The arithmetic port is attributed to the Alpöge / Claude / Anthropic development via lsernau/grh-lean. Each argument indicates what it takes as input. The 29 entries in Descent §16 marked “Argument” have paper arguments under their hypotheses. That count is neither a formal certification nor a count of the whole project's open claims. The chapters use local notation. In particular $a$ can denote a jet degree or a zero displacement.
