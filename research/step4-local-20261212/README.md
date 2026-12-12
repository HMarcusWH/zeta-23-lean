# Step 4 research · 12 December 2026

**RH, C1 and the independent Step 4 upper remain OPEN.** This package extends the research at [PR 333, d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101). Its two objectives are to shorten the existing arithmetic argument and to eliminate the use of that construction from the spectral argument. These goals have different proof obligations.

Start with [the two-route overview](local/proofs/Overview.md). The [arithmetic comparison](local/proofs/Comparison.md) identifies four retained inputs. [The single determinant test](local/proofs/Scale.md) gives the quantifiers for the spectral problem. Earlier reports below describe earlier stages of the analysis and their own assumptions.

## What changes mathematically

### A second arithmetic route and a spectral sign test

[The theta transfer](transfer/Bridge.md) establishes the exact spectral growth rate of a distance from a convex hull. A violation produces a single prime-counting set valid at all required dilations. Over the rationals the resulting contradiction uses Theorem 4.2, Lemma 4.3 and Theorems 5.5–5.6 of the [December 11 Dedekind preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex). This paper implication bypasses the earlier arithmetic comparison. It retains a different arithmetic upper. The external proof and this transfer have no new Lean admission here.

[The singular value estimates](transfer/Matrix.md) recover all ordered disk displacements with uniform error $O(\log^2 N/N)$ and give a faster scalar bound. [The determinant derivative](transfer/Leakage.md) converges to the number of right zeros with multiplicity. For a finite count it approaches the integer from above eventually. In particular $B_N\le2$ at arbitrarily large indices suffices.

There is also a sign test using just the first $N$ Taylor coefficients of the function in Prediction. With $A$ the corresponding triangular convolution, $d=\max(41,\lceil\log_2(N+1)\rceil)$ and $e_0$ the first coordinate vector, the remaining target can be written
$$
 \forall M\ \exists N\ge M\qquad \det(AA^*-2^{-d^3}e_0 e_0^*)\ge0.
$$
[Leakage §7](transfer/Leakage.md) proves positivity for $1\le N<2^{97}$ from the previously verified height. Extending the sign to arbitrarily large indices by spectral estimates alone remains open. [Fixed affine radical tests](transfer/Radical.md) give signed bounds for a restricted family and an obstruction to controlling the absolute error of prime replacements. The abc height conclusions are not assumed.

### Fewer translated families and one final local test

For the aggregate comparison stop the greedy range construction at $q/D\le 1/(b x_1^2)$. Here $q$ is missing rank, $D$ is row dimension and $C$ is column dimension. The resulting bound is
$$
 |S|C/D\le\log b + 2(\log b)^{1/6}+2.
$$
It replaces the earlier leading allowance $2\log b$. This deliberately relaxes the earlier rank requirement. Select the norm and all untwisted witnesses before the denominator prime, the embedding and the shared twist. The factor $4+3r/k$ tends to seven. With the retained orbital, geometric, Galois, period and local estimates this gives the paper deduction
$$
 E_Q(x)\le(7+o(1))\varphi(Q)x^{-1/2+4\epsilon}.
$$
The moduli and prime are fixed before the limiting threshold. This does not produce the older universal rank and marked-product certificates or an independent validation of the lower inputs. See [the retained estimates](local/proofs/Lower.md), [the local test](local/proofs/OnePrime.md), [the restricted length input](local/proofs/Ribet.md) and [the comparison audit](local/proofs/Audit.md).

### A two-vector spectral criterion

Now $q$ is the width parameter in [Scale](local/proofs/Scale.md), unrelated to missing rank. Use two different modulation frequencies, each an exact line ordinate. The paper establishes $\lambda_{\min}>10^{-36}$ for the specified pair throughout $20\le q\le 2.4\cdot10^{12}$, $n\ge20\,000$ and $0\le t\le n$. It uses [Platt and Trudgian's verified height](https://arxiv.org/abs/2004.09765) and an estimate for the whole high tail. The integer $n$ has no upper cutoff. The scale $q$ does.

At $t=n$ the required supplier is
$$
 \forall Q\ \exists q\ge Q\ \forall N\ \exists n\ge N
 \quad \det A_{q,n}(n)\ge -1 .
$$
The same $q$ must work for arbitrarily late $n$. An off-line site forces failure for every sufficiently large fixed $q$. Taking $q$ sufficiently large after each fixed $n$ always gives passing pairs by Scale §6. The proof of the required order, or equivalently the exclusion of a finite first crossing, is open.

The [Lean module](../../Zeta23/Step4Compression/Native/LocalScale.lean) treats the removable multiplier, its limit, growth despite the square-root correction, the determinant implication and order of quantifiers. Its site set and matrix entries are parameters. The hypotheses on the diagonal and the escaping mixed entry require the analytic estimates of Scale. The application to the actual physical vectors, the numerical bounds and the independent cofinal estimate are outside this module. The module is standalone and has no terminal claim authority.

### Joint limits and a positive determinant approximation

The [moving-scale proof](local/proofs/Moving.md) takes $n\le q\le n\lceil\log_2 n\rceil$ with integer $q$. On the interval $[n,n+\exp(-(\log n)^2)]$ the normalized log of the negative determinant part has rate twice the maximum horizontal defect, interpreted as a supremum. This holds for the grid median and for one computable fixed offset in the rescaled interval. No separation between two discarded zeros is assumed. The proof does not select zero offset.

The [unconditional bound](local/proofs/LargeWidth.md) covers every sufficiently large $n$ and $q\ge8e^{n/2}/\sqrt n$ in the same interval. The two ranges do not overlap asymptotically. The [comparison construction](local/proofs/Insufficiency.md) preserves finite prime and low-zero data and positive theta density while changing the completion and some large primes. It shows the limits of using just those weaker properties.

The [Cayley prediction path](local/proofs/Prediction.md) uses positive ordinary Gram matrices. An explicit error bound controls convergence of the normalized log determinant ratios to a nonnegative excess $D$. A zero count gives $D<1.5\cdot10^{-11}$, improved to $7.76\cdot10^{-12}$ with the explicit density input. Proving $D=0$ is equivalent to the missing upper. All four chapters are paper arguments.

### Other paths and their dependencies

| Question | Paper argument | Boundary |
|---|---|---|
| Can S1-N2 or S2 use fewer prime observations? | [Shrinking windows](advances/proofs/Short.md), [peak selection](advances/proofs/Peak.md), [filtered jets](research/s12/FilteredJet.md), [moving primes](research/s12/DoubleRange.md) | A bound averaged over conductors need not supply the fixed conductor. |
| What does S3 need? | [Mass](advances/proofs/Mass.md), [unfolding](advances/proofs/Unfolding.md), [sieve](advances/proofs/Sieve.md), [rows](research/rows/Rows.md), [coverage](research/s34/Coverage.md) | The actual orbital and comparison inputs remain in the dependency chain. |
| Where do S4 and S4.Q enter? | [Marked transfer](advances/proofs/Marked.md), [periods](advances/proofs/Periods.md), [one degree](research/rows/OneDegree.md), [clearing](research/m48/Transfer.md) | The choice of basis and preimages precedes the final local selection. |
| Can S34, S34+ and S34+.S share the cost? | [Descent](advances/proofs/Descent.md), [joint budget](advances/study/continuation/Synthesis.md), [rebasing](advances/study/continuation/Rebase.md), [fixed window](research/rows/FixedWindow.md) | The joint estimates have to hold on the same datum. |
| Is the GWIN second scale affordable? | [Fixed conductor](advances/study/continuation/GWIN.md), [new comparison §4](local/proofs/Comparison.md) | The estimate at the later time leaves the first-scale price to be paid. |
| Does the Encabulator give the S5 upper? | [Discrete to literal](linkup/Deficit.md), [cofinal windows](linkup/Cofinal.md), [local field at every fixed order](local/proofs/LongField.md) | Either one-sided ramp estimate would suffice. The independent all-scale estimate remains open. |
| Can the prefix or divisor bounds replace it? | [Prefix terms](advances/study/continuation/Native.md), [saddle](research/s5/Saddle.md), [exact cover cost](local/proofs/Divisor.md), [regularity](local/proofs/Regular.md) | The fixed quadratic prefix and the specified regular positive replacements face explicit obstructions. |
| Can one signed detector suffice? | [Cayley powers](research/det2/Cayley.md), [rotated comb](linkup/RotatedComb.md), [comb energy](linkup/CombEnergy.md), [Schur loss](research/schur/SchurShrinking.md) | Detecting a growing contribution leaves the independent upper to prove. |
| Can tests use a shrinking interval? | [Two translates](local/proofs/Shell.md), [finite two-vector check](local/proofs/Pair.md) | The bound through $17\cdot10^9$ concerns a different vector family from Scale. |
| Does a positive average control the whole interval? | [Theta kernel and failure energy](local/proofs/Theta.md), [central entry](local/proofs/Sphere.md), [fourth-power samples](linkup/Quarter.md) | One success per block and a continuous sign check through $79.1$ leave the failure energy uncontrolled at unbounded scale. |
| What about the remaining analytic alternatives? | [Damped range](advances/study/continuation/AB.md), [taper](advances/study/continuation/Taper.md), [prolate comparison](advances/study/continuation/Prolate.md), [fixed aperture](research/det2/Aperture.md) | Each estimate has its own support, normalization and complement requirements. |

## Source collections and verification

The six collections are [earlier derivations](advances/study/continuation/README.md) with the [eleven-path review](advances/proofs/README.md), [two-vector source](sources/spectral/Determinant.tex), [arithmetic and spectral alternatives](research/README.md), [Encabulator comparison](linkup/Overview.md), [local results](local/proofs/Overview.md) and [the transfer](transfer/Bridge.md). Private research inventories, historical graph files, original manuscript archives and generated reports are excluded. References to earlier checks in the dated chapters retain their original scope. Local links replace shared-folder links where a source is included.

The arithmetic development is credited to Levent Alpöge, Claude and Anthropic. See the [port notice](../../Zeta23Arithmetic/PORT_NOTICE.md) and [upstream revision](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact). The prior [formal verification state](../../docs/CURRENT_STATE.md) and [PR 333 contracts](../../verification/step4-pr333/README.md) remain separate.

From the repository root, use Python 3.11 or later with SymPy 1.14, mpmath 1.3 and a C++20 g++ compiler. The runner checks the source inventory first, launches each Python program with assertions enabled and rebuilds the window brackets in a temporary directory before verifying their SHA-256 and passing them to the second checker.

~~~sh
python3 -IB research/step4-local-20261212/check.py
python3 -IB research/step4-local-20261212/check.py --group local
python3 -IB research/step4-local-20261212/check.py --group transfer
lake build Zeta23.Step4Compression.Native.LocalScale
python3 -B -m unittest research.RHRC.integration.documentation_combined.test_step4_local_scope
python3 -B -m research.RHRC.integration.documentation_combined.merge_all_scope --check-classification
~~~

There are 52 finite programs. They include exact arithmetic, directed inequalities and diagnostic numerical examples. A successful replay does not verify the infinite arguments. The source checker binds the parent tree, exact new paths, blob identities, graph classifications and standalone role. Recomputing the full registered compiler graph and qualifying the mathematical suppliers are separate steps. No existing expected type, theorem body, workflow, original registry or compiler pin is replaced.
