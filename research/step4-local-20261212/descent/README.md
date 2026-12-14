# Can the independent upper be reduced to a single descent?

**13 December 2026. RH, C1 and the independent spectral upper remain open.** The key change is a test with a fixed source, one real comparison and no exceptional indices. The proof of the reduction is on paper. The exact numerical verifiers cover the finite computations listed below. No new Lean theorem is claimed.

## Main result

Use $H=\xi'/\xi$ for the entire completed function's logarithmic derivative, $h_j=[z^j]H(3/2+2z/(1-z))$, and
$$
 Q(X)=\frac{(1-X)(1+iX)}4,\qquad
 D_m=\sum_{k=0}^{2m}[X^k]Q(X)^m\,h_{m^2+k}.
$$

The [fixed-center proof](filter/Filter.md) gives
$$
 \mathrm{RH}\ \Longleftrightarrow\
 |D_{m+1}|^2\le |D_m|^2\quad\text{for arbitrarily large integers }m.
$$
Under failure the ratio of successive magnitudes tends to infinity. The filter separates sites with identical radii, even without an assumption about a rightmost zero. Under RH the ratio has a limit below $0.054$.

Using the [published zero verification through $3\cdot10^{12}$](https://arxiv.org/pdf/2004.09765#page=2) and the [coefficient enclosures](xi/Xi.md), the ratio is below $1/4$ at every integer $1\le m<2.25\cdot10^{26}$. The bound on $m$ counts indices in this new sequence. The proof uses a common estimate outside the first fourteen comparisons. It does not extend the verified zero height. The [slope calculation](filter/Slopes.md) explains why the resulting region of validity has unbounded extent but still misses the required quantifier.

[Two inserted quartets](filter/Filter.md#5-a-control-with-tied-growing-sites) provide a test with exactly tied growth rates. They change the completed function. The modified sequence decreases at 4000 and increases at 4500. This test checks detection of a late failure.

## Other routes tested

| Route | Result and boundary |
|---|---|
| [Tilted coefficients](tilt/Descent.md) | A single varying-center coefficient per order suffices. The exact table gives 42 decreases and 21 increases among 63 consecutive comparisons. The proof needs infinitely many decreases. |
| [Theta perturbations](tilt/Theta.md) | Positive symmetric densities can retain any prescribed finite Taylor data while acquiring a quartet. The modification changes the exact Jacobi series and Euler product. |
| [Scattering](scattering/Scattering.md) | A single boundary derivative equals a signed sum with strictly positive weights for all off-line pairs on the right. The opposite sign bound is missing. Two sum-of-squares checks cover local estimates. |
| [Real interpolation](average/Average.md) | At $L=100$, 256 real samples reproduce all ten previous enclosures. A separate theoretical version needs $O(L^{1/8})$ real completed-function samples for the asymptotic decision. The version using polynomial roots has no numerical replay here. |
| [Euler products](moments/Moments.md) | Removing selected prime factors can change measured sums by an exponential amount while preserving several positivity constraints. This changes the functional equation. |
| [Earlier square blocks](multi/History.md) | Tiny changes in real Euler multiplicities can preserve other observations while moving a chosen block. The finite computation tests all 32 corners of a five-dimensional box. These perturbations need not have integer multiplicities. |

## Reproduce the experiments

Use a clean checkout of [Encabulator PR 20 at bdcc87b](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884). The earlier [contour program](../dual/contour/Contour.md) must be beside the descent directory under its original dual/contour path. Use Bash, Git, Python 3.12 with SymPy 1.14, Node 24 and GNU comparison utilities. Run one of the following from the directory containing this file.

~~~bash
bash replay.sh /absolute/path/to/Encabulator --portable
bash replay.sh /absolute/path/to/Encabulator --with-rust
~~~

The second mode also uses Cargo and Rust 1.85 with the locked dependencies already cached. It compiles the separate Rust proof verifier offline, checks the receipts and runs optimized Python on the 32 coupled cases. In both modes the script regenerates both tables twice, compares the finite targets with the recorded results and tests the real interpolation formula. Full proof directories, if present in the distribution, are compared byte for byte.

| LP study | Programs | Records |
|---|---:|---|
| Fixed and tilted coefficients, uniform estimates and planted controls | 13 | [Test results](filter/results.txt) and [intervals](filter/records/intervals.json) |
| Minimax combinations | 8 | [Test results](moments/moments.txt) |
| Coupled prime responses | 32 | [Test results](multi/results.txt) and [summary](multi/records/summary.json) |

The full run checked 53 original goals and 53 altered targets in each of Node, Python, optimized Python and [Rust](native.txt). This gives 212 admissions and 212 rejections. The two Python modes share an implementation. The [two polynomial identities](scattering/checks.txt) with 14 rejected mutations are additional. A portable LP receipt certifies the rational optimization after the analytic reductions. It cannot certify an infinite supply of descents.
