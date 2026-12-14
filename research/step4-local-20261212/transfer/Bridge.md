# A theta distance and a transfer to the rational tensor bounds

There are two statements with different hypotheses.

* Sections 1–2 compute the exponential rate of an ordinary distance in a real function space using the zeta spectrum alone. This is an identity, with no critical-line assumption.
* Sections 3–6 deduce the required upper estimate, and hence the critical line for the Riemann zeta function, **given four tensor results** of [the Dedekind preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex). The deduction bypasses its prime excess lemma, its final theorem, the abc preprint and the earlier [arithmetic comparison](../local/proofs/Comparison.md). The tensor upper bound itself uses arithmetic. A spectral-only proof of the upper estimate remains open.

The rational case allows an exact projection with a fixed positive envelope. We use this to round **any** sufficiently large separation of a convex hull into one fundamental domain working simultaneously at all required dilations. In particular there is no need to identify a rightmost zero, optimize a Gaussian or assume that zeros are simple.

## 1. A trace and a bounded projection

Write $z_\rho=\rho-1$ for each distinct nontrivial zeta zero, $d_\rho$ for its multiplicity and $\Delta=\sup_\rho(\Re\rho-1/2)$. Use the completed function $\xi$ and even positive kernel $\Phi$ of [Theta §1](../local/proofs/Theta.md). Here we **tilt** the probability density,
$$
 p(v)=e^{v/2}\Phi(v)/\xi(1),\qquad
 P(z)=\int e^{zv}p(v)\,dv=\xi(1+z)/\xi(1).
$$
All exponential moments are finite. The zeros of $P$ are exactly $z_\rho$ with the indicated multiplicities.

For a fixed prime $q$, let $\ell=\log q$ and let $K$ be the convolution of the indicator of $[0,\ell]$ with uniform probability on $[-1,1]$. It is Lipschitz, nonnegative, supported on $[-1,\ell+1]$ and $\sum_{j\in\mathbb Z} K(y+j\ell)=1$ everywhere. Its transform is
$$
 B(z)=\int K(v)e^{zv}\,dv=(e^{\ell z}-1)\sinh(z)/z^2,\qquad B(0)=\ell .
$$
It is nonzero for $-1<\Re z<0$ and bounded there by $C_q/(1+|\Im z|^2)$. Consequently
$$
 S(y)=-\sum_\rho d_\rho B(z_\rho)e^{z_\rho y}
$$
is real and locally uniformly absolutely convergent by the classical zero count. For $t\ge0$,
$$
 |S(t+v)|\le C'_q e^{-(1/2-\Delta)t+|v|},\qquad
 \int S(t+v)p(v)\,dv=0.                                      \tag{1}
$$

Fix a nonreal pair with upper member $\rho_*=\beta+i\gamma$, multiplicity $b$, and put $z_*=\rho_*-1$. There is a real $f=O(p)$ with transform
$$
 F(z)=P(z)/[(z-z_*)(z-\overline{z_*})]^b .
$$
Indeed, for each division by $z-c$ replace the current density $r$ by
$e^{-cv}\int_v^\infty e^{cu}r(u)\,du$. The full integral is zero at each division so the negative left tail gives the same function. The bounds $\Phi(v)\asymp\exp(9|v|/2-\pi e^{2|v|})$ for $|v|\ge1$ show both tails are $O(p(v)e^{-2|v|})$ if $r=O(p)$. For example on the positive tail substitute $x=e^{2u}$ and use $\int_X^\infty x^a e^{-\pi x}\,dx\ll_a X^a e^{-\pi X}$ for $X\ge1$. On compact sets use strict positivity. Integration by parts gives the asserted division. Conjugate symmetry of the final transform and Fourier uniqueness give reality.

For small fixed $\epsilon>0$ the probability density $g=p+\epsilon(f-F(0)p)$ lies between $p/2$ and $3p/2$. Exactly two terms survive,
$$
 \int S(t+v)g(v)\,dv
 = -2b\epsilon\Re\{B(z_*)F(z_*)e^{z_*t}\}
 = A e^{-(1-\beta)t}\cos(\gamma t+\phi),\qquad A>0.          \tag{2}
$$
The amplitude can depend arbitrarily badly on this pair. It is fixed before the limit.

## 2. A spectral identity and a sufficient upper

Fix $0<\delta<10^{-3}$, $a=1/2-\delta$, $\kappa=\delta/1000$, $m=q^u$, $X=m^{1/a}$, $T=\log X$ with $u$ tending to infinity through integers. For an integer $R\ge1$ let $\mathcal H$ range over compact unions of intervals in $[1,m^\kappa]$ with logarithmic lengths and logarithmic intervening gaps in $[1/R,R]$ and number of components between $(\log m)/R$ and $R\log m$. Write
$$
 S_s(v)=S(T-\log s+v),\quad
 M(\mathcal H)=\inf_{\nu\in\mathcal P(\mathcal H)}
     \left\|\int S_s\,d\nu(s)\right\|_{L^1(p)},\qquad
 M_R=\sup_{\mathcal H}M(\mathcal H).
$$
Here $\mathcal P$ means Borel probabilities, an empty supremum gives zero and $\log0=-\infty$. The following identity involves **no prime inequality**.
$$
 \boxed{\sup_R\liminf_{u\to\infty}\frac{\log M_R}{T}
 =\sup_R\limsup_{u\to\infty}\frac{\log M_R}{T}
 =-(1/2-\Delta)(1-a\kappa).}                              \tag{3}
$$
Equation (1) gives the upper for every probability. For the reverse fix a pair as above and $0<\tau<\kappa$. On
$(\kappa-\tau)\log m\le\log s\le\kappa\log m$
take all full closed components of $\cos(\gamma(T-\log s)+\phi)\ge1/2$. Lengths and gaps on the log scale are $2\pi/(3\gamma)$ and $4\pi/(3\gamma)$ and the count is $\gamma\tau\log m/(2\pi)+O(1)$. A fixed $R$ suffices for all large $u$. Testing against $g/p$, of norm at most $3/2$, gives for every probability the lower bound
$$
 M(\mathcal H)\ge (A/3)X^{-(1-\beta)(1-a(\kappa-\tau))}.
$$
Now let $\tau$ decrease to zero and take the supremum over pairs. There are no real zeros in the open strip, by the alternating series for real $0<s<1$. No common $R$ across the pairs is required.

Put $\eta=m^{-1+\kappa}$. It suffices that, for arbitrarily small $\delta$ and one fixed prime $q$ per $\delta$, each fixed $R$ admit arbitrarily large $u$ with
$$
                         M_R\le 8\eta .                      \tag{4}
$$
Indeed (3) then gives
$$
 0\le\Delta\le\tfrac12-\frac{a(1-\kappa)}{1-a\kappa}
 =\frac{\delta+a\kappa/2}{1-a\kappa}\longrightarrow0.
$$
The lower inequality follows from reflection. Conversely the critical line implies (4) eventually by (1), since $(1-a\kappa)/2>a(1-\kappa)$. Thus (4) is a precise independent target.

## 3. From separation to a single weight

Suppose $M(\mathcal H)>8\eta$. The map $s\mapsto S_s$ is continuous into the real space $L^1(p)$ by (1) and dominated convergence. Its averages form the closed convex hull of its image, by compactness of the probability measures and uniform approximation of the continuous vector-valued map by finite partitions of unity. Equivalently one can use only finite convex combinations and take the closure. Separation from the open ball of radius $8\eta$ gives a real $h$ with $\|h\|_\infty\le1$ and $\int hS_s p\ge8\eta$ simultaneously for $s\in\mathcal H$. By (1),
$$
 g=p\left(1+\frac{h-\int hp}{4}\right),\qquad
 p/2\le g\le3p/2,\quad \int g=1,\quad \int S_s g\ge2\eta .     \tag{5}
$$
This density may depend on the scale and the band. There is no dependence on the individual dilation.

Cut $g$ to $|v|\le r_X=\tfrac12\log\log X$ and renormalize to $g_0$. By (1) and the tail estimate in §1 this changes (5)'s last integral by $O_q(X^{-\pi}(\log X)^C)=o(\eta)$ uniformly. Define
$$
 W(y)=\int g_0(v)K(y-v)\,dv.
$$
It has the same Lipschitz bound and period sum as $K$, and support in $[-1-r_X,\ell+1+r_X]$.

On $y>1$ the ordinary logarithmic explicit formula, in the normalization of [Shell §2](../local/proofs/Shell.md), gives
$$
 S(y)=\sum_{n\ge2}\frac{\Lambda(n)}n K(\log n-y)-\ell
       +\sum_{j\ge1}\int K(v)e^{-(2j+1)(y+v)}\,dv .            \tag{6}
$$
In detail, apply the distributional derivative of the explicit formula for $\psi(e^x)$ on $x>0$ to $e^{-x}K(x-y)$. The pole contributes the integral $\ell$ and the trivial zeros contribute the displayed positive correction after rearrangement. One can first mollify $K$ on a compact support inside $x>0$ after translation. Its transforms maintain the summable bound of §1 uniformly, and uniform convergence suffices on the atomic side.

Put $Y=Xm^{-2\kappa}$ and $Z=Xm^{2\kappa}$. For $s\in\mathcal H$ every surviving integer is in $[Y,Z]$ for large $m$. The trivial correction is $O_q(e^{-3(T-\kappa\log m-r_X)})$. Powers of degree at least two cost $O(Y^{-1/2}\log^2 Y)$ by counting at most $O(\sqrt U\log U)$ such integers in a dyadic block $[U,2U]$. Replacing $1/p$ by $(p-1)/p^2$ for primes costs $O(\log Y/Y)$. All are $o(\eta)$ since $Y^{-1/2}/\eta=X^{-\delta}$. Averaging (6) therefore gives
$$
 \sum_{Y\le p\le Z\ \mathrm{prime}} w_p W(\log(sp/X))
 \ge \ell+(2-o(1))\eta,\qquad w_p=(p-1)\log p/p^2 .          \tag{7}
$$
Throughout, $Y/(qm^2)\to\infty$ and $Z\le m^{2.01}$ eventually.

## 4. A rational mesh with separated endpoints

Here is a rounding construction adapted to (7). No random displacement of the cuts is needed. The phase space for multiplication by $q$ is $[1,q]$ with endpoints identified. First subdivide at $u_j=j/m^2$ for $m^2\le j\le qm^2$. Let $D=\lceil m^{3/2}\rceil$. For the $j$th coarse interval use
$$
 v_k=\frac{(D+1)(D+k)}{D(D+k+1)}
     =1+\frac{k}{D(D+k+1)},\qquad
 k_j=\left\lceil\frac{D(D+1)}{j-D}\right\rceil .
$$
The first $u_jv_k\ge u_{j+1}$ occurs at $k_j$. Retain $u_jv_k$ for $0\le k\le k_j-2$ followed by $u_{j+1}$. Indeed $k_j\asymp_q m$ and $v_{k+1}-v_k=(D+1)/[D(D+k+1)(D+k+2)]$. The last step is between one and two such steps in size, with the appropriate factor $u_j$. All phase lengths are $\asymp_q m^{-3}$. There are $O_q(m^3)$ cells.

For each cell $C$ choose exactly one integer lift $l$ with probability $W(\log c_C+l\ell)$, where $c_C$ is its midpoint, independently across cells. This is a probability law by the period sum. Only $O_q(1+\log\log X)$ lifts are possible per cell and $q^{|l|}\ll_q\sqrt{\log X}$. The closed intervals $q^l C$ therefore all lie in $[m^{-\kappa},m^\kappa]$ for large $m$. Let $L$ be their union and $L^\circ$ the union after trimming each selected interval at both ends by $m^{-25}$ in ordinary coordinates.

These sets meet [Definition 3.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1619-L1647) with $B=26$. The untrimmed cells represent each orbit once away from endpoints, so $|L|_{\log}=\ell$. Any positive gap between them contains an entire omitted cell of the periodically extended mesh. The cell lengths there, as well as the selected lengths, are $\gg_q m^{-3-\kappa}$ in the indicated band. Trimmed gaps are at least $2m^{-25}$ and the distance to the complement of $L$ is at least $m^{-25}$. Lost logarithmic measure is $O_q(m^{3+\kappa-25})\le m^{-3}$. The conditions on $\mathcal H$ already hold with constants fixed by $R$.

Two separation properties are needed for every fixed $s$.

1. Distinct primes in $[Y,Z]$ project to different phase cells. Use half-open cells to assign boundary points. Otherwise, ordering the primes $p>p'$, we would have $|p-q^k p'|\ll_q Zm^{-3}<1$ for an integer $k\ge0$. This is a nonzero integer.
2. At most one prime in this range has $sp/X$ within $m^{-25}$ of **any** possible untrimmed endpoint. In lowest terms every such endpoint $E$ has denominator at most $m^6$ and numerator and denominator with all prime factors below $Y$. This follows from the displayed factorization, $j\le qm^2$, $D+k+1=O_q(m^{3/2})$, and the lift bound. For two distinct primes and corresponding endpoints we would have
$$
  m^{-12}\le |p'E-pE'|\le 2Z m^{-25}<m^{-12}.
$$
The nonvanishing follows by the valuation at $p$ and holds also for coincident endpoints.

Except for that one possible prime, inclusion of $sp/X$ in $L^\circ$ has probability $W(\log(sp/X))+O_q(m^{-3})$ by Lipschitz continuity on its lifted cell. This includes a lift of probability zero, since there the midpoint weight vanishes. At an exact phase endpoint the trimmed indicator is identically zero. Moving from closed to half-open cells for assigning independent choices thus causes no additional error. The total difference in expectation from (7) is
$$
 O_q(m^{-3}\log^2 X+\log X/Y)=o(\eta).
$$

## 5. All dilations at once

For fixed $s$ the trimmed prime contributions are independent by property 1, each in $[0,w_p]$. Their squared ranges sum to $O(\log^2 X/Y)$ by comparison with the sum over integers. Hoeffding's inequality bounds the probability of falling below the expectation by $\eta/2$ by
$$
 \exp(-c\eta^2Y/\log^2 X)=\exp(-c X^{2\delta}/\log^2 X).
$$
To use this uniformly, form the finite list of all $s=XE/p$ using **all possible trimmed endpoints** $E$ and all primes in $[Y,Z]$, before the draws. Include the endpoints of $\mathcal H$. Test all list points in $\mathcal H$ and one point of every complementary interval inside $\mathcal H$. The list has polynomial size in $m$. On each such interval every outcome's sum, and hence its expectation, is constant. A union bound gives a realization working on the whole band. The margin in (7) yields for all sufficiently large scales
$$
 \sum_{p\ \mathrm{prime},\ sp/X\in L^\circ} \frac{p-1}{p^2}\log p
             \ \ge\ \log q+m^{-1+\kappa}
             \qquad (s\in\mathcal H).                       \tag{8}
$$
This is exactly [(3.4)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1685-L1706) over $\mathbb Q$. Every prime is unramified, the group is trivial, $d=1$, the sole place has local degree one and $(\alpha)=(q)$. The same $L^\circ$ works even when the dilation is selected after the domain.

## 6. The imported contradiction and its limits

Fix $\delta$ and choose $q$ large enough for Theorem 5.6 **before** choosing the bands. If (4) fails for some fixed $R$, then $M_R>8\eta$ at every sufficiently large $u$. Choose a witnessing $\mathcal H$ at each such scale. Sections 3–5 give regular data satisfying (8) throughout that family. The scales $X=q^{u/a}$ are explicitly allowed. No compactness or uniformity over $R$ is needed.

The following are external inputs, numbered as in the pinned preprint.

* [Theorem 4.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2361-L2382) supplies the geometric functional $H$ and a local functional at $(q)$, taking for example $\lambda=1$ over $\mathbb Q$.
* [Lemma 4.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2488-L2503) supplies an associated residue functional $J$.
* [Theorems 5.5 and 5.6](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2977-L3002) apply to the **same** $H,J$ and regular data. The latter constructs an admissible family independently of (8). The former applies to every admissible family in view of (8).

Writing $\mathcal T$ for the constructed tensors and $A_m=\lfloor\sqrt{\log m}\rfloor$, their excess per lane satisfies
$$
 \frac{\log q}{200}\left(\int_2^3\frac{dt}{(1+t^2)^{3/2}}\right) A_m-o(A_m)
          \le e(\mathcal T)\le o(1).
$$
The coefficient is strictly positive. This contradiction proves (4) under the four inputs. Equation (3) and reflection now force $\Re\rho=1/2$ for every nontrivial zero. Consequently the spectral Weil pairing on test vectors is a sum of positive Gram forms, the excess of [Prediction](../local/proofs/Prediction.md) is zero and the count in [Leakage](Leakage.md) vanishes in the limit. The absolutely summable ramp expansion in [LongField](../local/proofs/LongField.md) then gives $G(x)=O(\sqrt x)$, hence the two stated window bounds by integration. Each consequence here retains the external hypotheses.

### Provenance and proof status

The deduction is on paper. In particular [the prime sensors](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L6452-L6466) and the finite-place argument in Theorem 5.5 use arithmetic. They replace the earlier construction for this implication. They do not establish (4) by native spectral estimates alone. The auxiliary [finite checks](verify_bridge.py) test identities and a small mesh.

The upstream [Lean endpoint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) composes its own prime target, digit primes and comparison bounds. Its [scale conventions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean) include $m=B^J$, $X=m^2 B^{100}$ and a target margin $B/m$, where $B$ denotes the upstream base. Those are different parameters from the printed proof used here. The present argument does not import that endpoint, establish a Lean adapter, or independently certify the upstream build. See also the [upstream scope note](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md). The source of the printed statements is pinned at commit 0a7d702ba75db81ba09de7600adeefcd637588c1, with TeX SHA-256 7231eac3da04b6f8792231b635667fc9b011441e90845778a89990e4068f2916.
