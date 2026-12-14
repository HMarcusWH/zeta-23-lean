# Step 4 research · 12 December 2026

**RH, C1 and the independent Step 4 upper remain OPEN.** This package extends the research at [PR 333, d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/tree/d50f2d2131e7ea8579773dffb3b2b1ada46a4101). Its two objectives are to shorten the existing arithmetic argument and to eliminate the use of that construction from the spectral argument. These goals have different proof obligations.

Start with [the two-route overview](local/proofs/Overview.md). The [arithmetic comparison](local/proofs/Comparison.md) identifies four retained inputs. [The single determinant test](local/proofs/Scale.md) gives the quantifiers for the spectral problem. Earlier reports below describe earlier stages of the analysis and their own assumptions.

## What changes mathematically

### Descent tests on 13 December

[The fixed-center comparison](descent/filter/Filter.md) uses one real inequality on consecutive filtered coefficients. It suffices to prove a descent for arbitrarily large orders. Using an existing finite zero verification and the low coefficient enclosures gives a factor-of-four decrease at every integer $1\le m<2.25\cdot10^{26}$ in this new index. [The slope calculation](descent/filter/Slopes.md) locates the missing unbounded estimate. The [experiment index](descent/README.md) includes the tilted, scattering, interpolation and perturbation studies and the Encabulator replays. The results are mathematical research and finite checks. No change to the terminal proof or to any Lean source is claimed.

### Signed scalar experiments on 13 December

[The one-sided reduction and the full replay](dual/README.md) replace a determinant test by a sufficient lower bound on individual derivative energies, allowing a small exceptional set. At $L=49/4$ two exact mesh optima fall strictly below the continuous target. [Paired residuals](dual/Transfer.md) control the approximation error for all sufficiently large $L$. [Vertical-line samples](dual/contour/Contour.md) give an alternative finite formula with error tending to zero. The test $u_j\ge-3L/8$ passes on 88 probes at nine square lengths through 400 without a zero table. The signed bound on an unbounded sequence remains open.

### Adjacent determinant signs

[Five spectral studies](spectral/README.md) use the same pinned Encabulator and separate the full matrix from the derivative pairs. At $K=\lfloor L/\log L\rfloor$ it suffices to obtain $\lceil\sqrt L\rceil$ determinants at least $-1$ at arbitrarily large lengths. The [new sign count](spectral/jet/Orders.md) includes an analytic bound through log length $10^{116}$ for these selected pairs. A [weighted comparison spectrum](spectral/boot/Barrier.md) shows a limitation of finite-height arguments. The [parity counts](spectral/matrix/Index.md), [boundary pivot](spectral/cayley/Pivot.md) and [short prime observations](spectral/sign/Events.md) leave the independent sign open.

### Strict positivity for derivative pairs

[Three low zeros](spectral/jet/Strict.md) give a strict lower eigenvalue bound on every adjacent pair through $10^{43}$ and the first $\lceil\sqrt L\rceil$ pairs through $10^{88}$ for real log lengths starting at 40. The earlier full matrix result covers smaller lengths for this cutoff. The [additional replay](spectral/jet/strict.py) checks ordinate enclosures, 864 ratio bounds and a two-variable Encabulator certificate. This finite argument leaves the cofinal condition open.

### Encabulator experiments

[The four new studies and their replay instructions](encabulator/README.md) use the pinned Encabulator PR 20 checkout. The [compact filter](encabulator/filter/Filter.md) proves a positive floor on every interval of length at most $5.87$ with no mode cutoff. Additional bounds cover up to 1,000,001 modes through length 16 and up to 33 modes through length 40. The [nine-index test](encabulator/weil/Stencil.md) reaches 620 in one direction per admissible stride. The [sign-count criterion](encabulator/ramp/Oscillation.md) and [integer factorial reduction](encabulator/products/Products.md) still require independent estimates at arbitrarily late indices.

### What one interval of Weil positivity would imply

[Endpoint §§8–9](origin/endpoint.md) uses the original compact Weil form with support length $R$ and $X=e^R$. For each fixed $\epsilon>0$ sufficiently small, positivity at a large $R$ would force
$$
 |\Re\rho-1/2|\le\exp(-c_\epsilon X\log R/R)
 \qquad (|\Im\rho|\le(4\pi-\epsilon)X).
$$
A product using the true low divisor and a chosen density above it handles arbitrary multiplicities and clusters. Even without positivity at least $c_\epsilon X$ eigenvalues lie within $\exp(-(2\pi-\epsilon)X)$ of zero in absolute value. At a hypothetical first singular length the positive extension of the restricted distribution is unique and must acquire a logarithmic Fourier amplitude at the endpoint. Excluding that singularity, or proving nonnegativity on unbounded lengths directly, remains open.

[The band-limited test](origin/Band.md) gives exact best uniform bounds on the line. It produces a modified residual below $10^{-650\,000\,000\,000}$, paying the same exponential factor in its sensitivity to displacement. [The integer boundary calculation](origin/lattice.md) computes a signed tail of mass tending to $1/8$ and gives a finite necessary inequality at a putative reflected pair. The opposite estimate for the actual pair is missing.

### Positive integer comparisons

[The least common multiple recurrence](origin/Integer.md) gives one comparison of two positive integers at each index $m$. Holding on any unbounded sequence is equivalent to holding everywhere and to $D=0$. [The periodic sieve](origin/entropy.md) has a unit shift mean but needs a bound near its origin. Smooth perturbations can preserve this mean while failing at every large cutoff. [The classification of polynomial lattices](origin/replace.md) bounds what substitutions for the finite places of the Dedekind argument can achieve. These are paper results with [finite controls](origin/checks.py).


### What is settled for the reciprocal approximation

Use the fixed input $s=1/2+10(1+z)/(1-z)$, $F=(s-1)\zeta(s)/s$ and $1/F=\sum g_jz^j$ near zero. [Blocks](blocks/Blocks.tex) reduces the independent upper to $C_{n+k}\le2C_n$ at some $n\ge1$ for unbounded lengths $k$, where $C_n=\sum_{j<n}|g_j|^2$. A verified zero height supplies this for $k\le3\cdot10^{23}$. The standalone [Lean block proof](../../Zeta23/Step4Compression/Native/ReciprocalBlocks.lean) treats the discrete implications and the finite constants. The analytic estimates and the actual unbounded supply of good blocks are external obligations.

Write $D=\sum_{|\lambda|<1,F(\lambda)=0}-\log|\lambda|$ with multiplicities and $d=1-e^{-2D}$. Use one polynomial across the $k$ targets, degree below $M$ before shifting. Let $\Pi_N$ retain the first $N$ coefficients. The new paper results give
$$
 d-O\!\left(\frac{\log^2(2+k)}{\sqrt k}\right)
 \le \min_{\deg Q<M}\frac1k\sum_{j=1}^k\|\Pi_{M+j}(1-FQ)\|_2^2
 \le d+O\!\left(\sqrt{\frac{\log(2+M)}{M}}\right).
$$
The [damped construction](blocks/cutoff.md) controls every boundary zero together. For the ordinary positive Gram determinants in [Prediction](local/proofs/Prediction.md), the [Szegő upper](blocks/Szego.md) and localization at line zeros give the matching order $A_M-D\asymp\sqrt{\log M/M}$. The improved upper above follows by dropping the truncations and using $1-e^{-2A_M}$ for the optimum full residual. The [compressed shift estimate](blocks/Uniform.md) allows arbitrary sizes of the discarded coefficients. The lower estimate is uniform over all $M$. The limit in both dimensions is therefore exactly $d$. For the common construction the sufficient test in Blocks uses **total** error at most $1/2$. Merely averaging the errors for separately chosen polynomials would lose that test.

The [transpose calculation](blocks/Dual.md) concerns how large a common approximation must be. Under $D=0$, the smallest successful degree bound for the truncated total is $k^{3/2+o(1)}$, while the full norm requires order $k^2\log k$. If $D>0$, there is no success at sufficiently large $k$ at any degree. The improvement in the cost for the outer factor does not decide which case holds for $F$.

[Uniform §4](blocks/Uniform.md) expresses the obstruction as a single signed integral of the critical-line log modulus. Its weight has Fourier support below the first prime frequency. The pole correction survives. The independent step is to prove (11) in that section. The argument proves the reverse weak inequality and identifies the entire discrepancy.

[The first singular aperture](blocks/literature.md) would force a pole evaluation norm squared to grow at least inversely with the distance to the endpoint. [A Mellin perturbation](blocks/matrix.md) preserves the gamma symmetry, integer jumps and low data while inserting an off-line zero. [The Jacobi tail](blocks/theta.md) gives lower bounds on how many sites such changes can cost. [Archimedean substitution](blocks/ramp.md) tests what would happen if the finite-place input in the transfer were removed. None of these comparison functions is the actual zeta input.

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

The ten collections are [earlier derivations](advances/study/continuation/README.md) with the [eleven-path review](advances/proofs/README.md), [two-vector source](sources/spectral/Determinant.tex), [arithmetic and spectral alternatives](research/README.md), [Encabulator comparison](linkup/Overview.md), [local results](local/proofs/Overview.md), [the transfer](transfer/Bridge.md), [reciprocal sections](blocks/Uniform.md), [the local Weil spectrum](origin/endpoint.md), [the Encabulator tests](encabulator/README.md) and [the new spectral studies](spectral/README.md). Private research inventories, historical graph files, original manuscript archives and generated reports are excluded. References to earlier checks in the dated chapters retain their original scope. Local links replace shared-folder links where a source is included.

The arithmetic development is credited to Levent Alpöge, Claude and Anthropic. See the [port notice](../../Zeta23Arithmetic/PORT_NOTICE.md) and [upstream revision](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact). The prior [formal verification state](../../docs/CURRENT_STATE.md) and [PR 333 contracts](../../verification/step4-pr333/README.md) remain separate.

From the repository root, use Python 3.11 or later with SymPy 1.14, mpmath 1.3 and a C++20 g++ compiler. The runner checks the source inventory first, launches each Python program with assertions enabled and rebuilds the window brackets in a temporary directory before verifying their SHA-256 and passing them to the second checker.

~~~sh
python3 -IB research/step4-local-20261212/check.py
python3 -IB research/step4-local-20261212/check.py --group local
python3 -IB research/step4-local-20261212/check.py --group transfer
python3 -IB research/step4-local-20261212/check.py --group blocks
python3 -IB research/step4-local-20261212/check.py --group origin
lake build Zeta23.Step4Compression.Native.LocalScale
lake build Zeta23.Step4Compression.Native.ReciprocalBlocks
python3 -B -m unittest research.RHRC.integration.documentation_combined.test_step4_local_scope
python3 -B -m research.RHRC.integration.documentation_combined.merge_all_scope --check-classification
~~~

The parent runner executes 54 finite programs. Four earlier Encabulator programs and five program files in the latest spectral studies run separately using the pinned checkout and the instructions in the two indexes above. Run the new strict positivity check separately as described in [Strict §6](spectral/jet/Strict.md). They include exact arithmetic, directed inequalities and diagnostic numerical examples. A successful replay does not verify the infinite arguments. The source checker binds the parent tree, exact new paths, blob identities, graph classifications and standalone role. Recomputing the full registered compiler graph and qualifying the mathematical suppliers are separate steps. No existing expected type, theorem body, workflow, original registry or compiler pin is replaced.
