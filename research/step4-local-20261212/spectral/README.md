# Spectral tests at growing lengths

**The independent spectral upper is open.** These five paper arguments distinguish a sign requirement that would suffice, unconditional information about many eigenvalues, and a limitation of arguments based on bounded data. The finite Encabulator replays test individual steps. No theorem here uses the independent arithmetic construction or assumes a terminal proof of RH.

## A sign count at one length

Use $K=\lfloor L/\log L\rfloor$, $g=(D^2-1/4)\sin^{2K}(\pi t/L)$ on $[0,L]$, and $u_j=W_L(D^jg,D^jg)$ in the physical Weil pairing. Write $d_j=u_j u_{j+2}-u_{j+1}^2$. The [adjacent determinant theorem](jet/Orders.md) gives the following dichotomy.

* Under RH all these determinants are nonnegative.
* If the largest horizontal displacement in the supremum sense is $\Delta>0$, then at every sufficiently large real $L$, all but $L^{o(1)}$ of the $K-1$ determinants are negative of magnitude $\exp((2\Delta+o(1))L)$.

Thus it suffices to find $\lceil\sqrt L\rceil$ distinct indices with $d_j\ge-1$ at arbitrarily large lengths. Any fixed positive power less than one can replace the square root. Section 8 proves this for the first $\lceil\sqrt L\rceil$ indices on $40\le L\le10^{116}$, using published verification through height $3\cdot10^{12}$. This is an analytic interval bound. It permits small negative determinants and applies to selected pairs. The [earlier full matrix results](../encabulator/filter/Filter.md) have different quantifiers.

## Four complementary results

| Study | What it shows | What is missing |
|---|---|---|
| [Parity spaces](matrix/Index.md) | For $K=\lfloor L/4\rfloor$, at least $0.13L$ positive eigenvalues in each parity outside exponentially small sets of lengths. At every large length, at most $(15/416+o(1))L/\log L$ eigenvalues per parity are below $-e^{-L/\log L}$. | One large negative eigenvalue is enough to obstruct the upper. The derivative pairs can share a negative direction. |
| [Final pivot](cayley/Pivot.md) | Near a first singular interval, three successive normalized determinant ratios would satisfy a specific recurrence. At a regular fixed length the fine-mesh ratios converge uniformly to one. | Exclude the three-ratio pattern at arbitrarily fine resolutions in the growing range of §7. |
| [Prime events](sign/Events.md) | The horizontal displacement is the exact growth rate of local triangular prime discrepancies sampled at primes. There are also one-sided and sparse sign tests. | A bound in arbitrarily late windows is needed. The comparison in §6 changes the set of primes and the completion. |
| [Limits of finite-height continuation](boot/Barrier.md) | Weighted comparison spectra can agree with the actual explicit formula below $2\log\log T-\epsilon$ and fail positivity just above $2\log\log T+\epsilon$. They can also fail at unbounded lengths in the constant mode. | The real weights need not be integers and the complete zeta formula is preserved only locally. The examples are not counterexamples for zeta. |

## Reproduce the finite checks

Use a clean checkout of [Encabulator e4eb516](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/e4eb516643ceeae2cd2cce9cced053bfd22baafe) and run from this directory. The environment used Python 3.12, SymPy 1.14, Git and Node 24. The five program files run through four commands. The Node pivot check calls its Python enclosure generator. Generated records belong outside the authenticated source tree.

~~~sh
E=/absolute/path/to/Riemann-Encabulator-2
test "$(git -C "$E" rev-parse HEAD)" = e4eb516643ceeae2cd2cce9cced053bfd22baafe
python3 -B jet/replay.py "$E" "$(mktemp -d)"
python3 -IB matrix/check_index.py --repo "$E"
node cayley/checks.mjs "$E"
python3 -B sign/checks.py --analysis "$E/companions/discovery/analysis"
~~~

The jet replay checks a six-variable sum-of-squares identity, rejects twelve changes, and verifies three actual pairs at $L=49/4$ in Node and two Python modes. The parity replay checks 17 synthetic basis vectors. The pivot replay checks 44 constrained minima and rejects 44 corrupted multipliers. A single ratio enters the proposed band 82 times on known positive intervals. None of those occurrences satisfies the two extra relations. The event check covers 2,857 prime centers. The synthetic and finite checks do not certify the asymptotic statements. These extensions have no new Lean admission or native Rust proof receipt.

See the [research index](../README.md) for the other studies and verification layers.
