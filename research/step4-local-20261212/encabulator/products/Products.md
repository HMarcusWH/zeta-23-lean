# How many weighted factorials are needed in the LCM comparison?

The finite comparison of [Integer](https://github.com/HMarcusWH/zeta-23-lean/blob/5dc6dad4bce4b1fe1da777c2675132d31b324e95/research/step4-local-20261212/origin/Integer.md) permits an exact reduction by grouping equal floor quotients. We prove a threshold at exponent $1/3$ for a particular linear relaxation. It is a threshold for **information in this relaxation**. It does not settle the original unbounded comparison.

## 1. Integer products

Let $n\ge1$, $X=2n$, $m_i=\lfloor X/i\rfloor$ and let $\mathcal Q$ be the set of its distinct positive values. It has at most $2\sqrt X$ elements by splitting the indices at $\sqrt X$. For $q\in\mathcal Q$ put
$$
 C_q=\{m_{q+1}+1,\ldots,m_q\},\qquad
 a_q=\begin{cases}-X&q=1,\\ X&q\ge2,\end{cases}
 \quad c_q=\begin{cases}1&q=1,\\ -3&q\ge2.\end{cases}
$$
Thus $C_q$ is the cell of $d$ with $\lfloor X/d\rfloor=q$. Use the same $c_q$ even at unoccupied positive $q$. Compute positive integers $B_q$ in decreasing order of $q\in\mathcal Q$ by
$$
 B_i=\frac{m_i!}{\displaystyle\prod_{q\in\mathcal Q,\ q>i} B_q^{\lfloor q/i\rfloor}} .
$$
Define $H_m=\prod_{j=1}^m j^j$, $T(v)=v(v+1)/2$, and use the Möbius function $\mu$. For an integer $1\le K\le n$ put
$$
 \alpha_i=i\mu(i)-2i\,\mathbf1_{2\mid i}\mu(i/2),\qquad
 R_q=c_q-\sum_{i\le K}\alpha_i T(\lfloor q/i\rfloor).
$$
Omit the second term for odd $i$. Take $t_q=\max C_q$ when $R_q\ge0$, and $t_q=\min C_q$ otherwise. Our positive rational upper product is
$$
 P(n,K)=\prod_{i\le K} H_{m_i}^{\alpha_i}
        \prod_{q\in\mathcal Q} B_q^{a_q+t_qR_q}.               \tag{1}
$$
There are $O(\sqrt n)$ ordinary factorial observations and $K$ weighted factorial observations. This counts observations only. It is not a bound for the bit cost of constructing the products. Negative exponents are handled by clearing denominators.

**Theorem.** With $A_n$ as in Integer, $A_n^4/A_{2n}\le P(n,K)$ unconditionally. Fix $0<\theta<1$ and put $K_n=\lfloor n^\theta\rfloor$. Consider
$$
 \sum_{n\le m^2}P(n,K_n)\le 2^{\lfloor m^3/2\rfloor}.            \tag{2}
$$

* For $\theta>1/3$, (2) at arbitrarily large integers $m$ is equivalent to RH. In the affirmative case it holds for all sufficiently large $m$.
* For $\theta<1/3$, (2) fails for all sufficiently large $m$, regardless of whether RH holds. The same failure occurs even on replacing each $P$ by the optimal upper from the relaxation below.

In fact, under RH and for $0<\theta<1/3$, both the optimum and the explicit upper have the same order of logarithmic loss,
$$
 V(n,K_n)-J(n)=n^{2-3\theta/2+o(1)},\qquad
 \log P(n,K_n)-J(n)=n^{2-3\theta/2+o(1)}.
$$
Here $V$ is defined in §2. The endpoint $\theta=1/3$ is left open.

## 2. Quotient and dual bound

In the standard-form linear program take independent nonnegative real variables $x_d$, $1\le d\le X$. Impose
$$
 \sum_{d\le X}\lfloor m_i/d\rfloor x_d=\log(m_i!)\quad(i\in\mathcal Q),
 \qquad
 \sum_{d\le X} d\,T(\lfloor m_i/d\rfloor)x_d=\log H_{m_i}
       \quad(1\le i\le K).                                   \tag{3}
$$
Maximize
$$
 \sum_{d\le X}\big(4(n-d)_+-(2n-d)_+\big)x_d .
$$
Write $V(n,K)$ for the maximum. The actual input $x_d=\Lambda(d)$ is feasible by summing $\log j=\sum_{d\mid j}\Lambda(d)$ with weights $1,j$ respectively. Its objective is $J(n)=\log(A_n^4/A_{2n})$.

The original-coordinate identities are particularly simple. On $C_q$, $\lfloor m_i/d\rfloor=\lfloor q/i\rfloor$ and the objective coefficient is $a_q+c_q d$. Use cell masses $M_q=\sum_{d\in C_q}x_d$ and first moments $Y_q=\sum_{d\in C_q}d x_d$, zero on empty cells. The first observations in (3) are triangular in the masses, forcing $M_q=\log B_q$. In particular $B_q=\prod_{d\in C_q}\exp\Lambda(d)$, so the displayed divisions are exact. After fixing the masses, the feasible range of each first moment separately is precisely
$$
 M_q\min C_q\le Y_q\le M_q\max C_q.                            \tag{4}
$$
Every point lifts by distributing the mass between the two endpoints, also for a singleton by keeping all its mass there. The second observations become $\sum_q T(\lfloor q/i\rfloor)Y_q=\log H_{m_i}$. This proves the equivalence of the two optimization problems and attainment.

The calculation uses the row identities and lifting principle of [Encabulator discovery](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/discovery/METHOD.md) and the original-coordinate dual inequality of its [linear program](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/proof-runtime/domains/linear-program.md). Here the quotient keeps two linear forms per nonsingleton cell, since proportionality of the mass columns alone would lose the slopes. The logarithmic right sides are real. No rational runtime claim about their exact encoding is needed.

Using $\alpha_i$ times each weighted observation, the remaining cost has slope $R_q$ on cell $q$. Its maximum with the prescribed mass alone is at $t_q$. This proves in the original coordinates
$$
 J(n)\le V(n,K)\le\log P(n,K).                               \tag{5}
$$
The endpoint choice need not itself satisfy the weighted observations. The upper is a dual certificate. In fact there is the stronger product identity
$$
 \frac{P(n,K)}{A_n^4/A_{2n}}
 =\prod_{p^r\le X}p^{\,R_{q(p^r)}(t_{q(p^r)}-p^r)}\in\mathbb Z_{\ge1},
 \qquad q(d)=\lfloor X/d\rfloor ,
$$
since the slack on every individual coordinate is a nonnegative integer. The product is over prime powers with $r\ge1$. It equals one when $K\ge\sqrt X$, because (6) below leaves a residual only on singleton cells.

## 3. Sufficient number of observations under RH

Write $S(y)=\sum_{i\le y}\alpha_i$. The identity
$$
 \sum_{i\le q}\alpha_i T(\lfloor q/i\rfloor)=c_q
$$
follows by differencing in $q$, since convolution of $\alpha$ with $j\mapsto j$ gives the sequence supported at $1,2$ with values $1,-4$. Thus $R_q=0$ for $q\le K$. For $q>K$,
$$
 R_q=\sum_{j\le q/K}j\big(S(q/j)-S(K)\big).                   \tag{6}
$$
Assume RH. The [classical Mertens bound under RH, Murty and Saha, Remark 1](https://arxiv.org/pdf/1506.01945#page=4) and partial summation give $S(y)\ll_\epsilon y^{3/2+\epsilon}$ for every $\epsilon>0$. Using $0<\epsilon<1/2$ in (6) gives $|R_q|\ll_\epsilon q^2 K^{-1/2+\epsilon}$. The cell width in (4) is at most $XM_q/q^2$ and $\sum_{q>K} M_q=\psi(m_{K+1})\ll X/K$ by Chebyshev. Hence
$$
 0\le \log P(n,K)-J(n)\ll_\epsilon n^2 K^{-3/2+\epsilon}.        \tag{7}
$$
When $\theta>1/3$ this is $o(n^{3/2})$ for small enough $\epsilon$. Under RH, [Integer §3](https://github.com/HMarcusWH/zeta-23-lean/blob/5dc6dad4bce4b1fe1da777c2675132d31b324e95/research/step4-local-20261212/origin/Integer.md) gives $J(n)\le 0.47(\log2)n^{3/2}$ for $n\ge2$. The gap to $0.5\log2$ absorbs (7), the logarithm of the number of summands, the rounding in (2), and finitely many starting terms. If RH fails, (5) and Integer §§2,4 instead show eventual failure of (2) for every choice of $K_n$.

## 4. A lower bound for variation of the dual coefficients

The following lemma is needed to rule out *all* dual choices when few observations are retained. Continue to assume RH. For every fixed $\eta>0$ and $0<\epsilon<1/2$, and every sufficiently large integer $K$, some integer $k\in[K,K^{1+\eta}]$ satisfies
$$
 \min_{b\in\mathbb R}
 \sum_{k<q\le3k/2}|S(q)-b|\ge k^{5/2-\epsilon}.               \tag{8}
$$

To prove this put $a(t)=e^{-3t/2}S(e^t)$ for $t\ge0$, zero otherwise. It is subexponential by the Mertens bound. Its Laplace transform for $\Re s>0$ is
$$
 F(s)=\frac{1-2^{1/2-s}}{(s+3/2)\zeta(s+1/2)} .
$$
Indeed the identity holds first by absolute convergence, then throughout the half-plane by analytic continuation. At any critical zero $1/2+i\gamma$ there is a pole at $i\gamma$ of the same order $b\ge1$, since the numerator cannot vanish there. Existence also follows from RH and the ordinary zero count.

Suppose (8) fails throughout the proposed range. Put $T_0=\log K$. Start at $k=K$ and replace $k$ successively by $\lfloor5k/4\rfloor$ while $k\le K^{1+\eta}$. The adjacent intervals of indices in (8) overlap in $\gg k$ points. Thus their minimizing medians differ by $O(k^{3/2-\epsilon})$, by summing the triangle inequality over the overlap. The initial median is $O_\delta(K^{3/2+\delta})$ for every $\delta>0$. Geometric summation bounds later medians by $O_\delta(K^{3/2+\delta}+k^{3/2-\epsilon})$. Consequently for some $\kappa>0$
$$
 \int_{(1+\eta/2)T_0}^{(1+\eta)T_0}|a(t)|\,dt
      \ll e^{-\kappa T_0}.                                   \tag{9}
$$
Indeed the shells cover the interval after exponentiating and rounding down. Each shell meeting it has $k\gg K^{1+\eta/2}$ and contributes $O_\delta(K^{3/2+\delta}k^{-3/2}+k^{-\epsilon})$, by integrating on $q\le e^t<q+1$. Choose $\delta<\eta/4$ and sum.

Set $\beta=1+3\eta/4$. The normalized Gaussian integral
$$
 \int a(t)e^{-i\gamma t}
     \frac{e^{-(t-\beta T_0)^2/(2T_0)}}{\sqrt{2\pi T_0}}\,dt
$$
is exponentially small by (9) and the subexponential bound on the two tails. For the tails use $|a(t)|\ll_\delta e^{\delta t}$ with $\delta$ sufficiently small depending on $\eta$ and complete the square. On the other hand Fourier inversion of the Gaussian with a fixed tilt $\sigma>0$ writes the integral as
$$
 \frac1{2\pi i}\int_{\Re s=\sigma}
 F(s)\exp\big(T_0[\beta(s-i\gamma)+(s-i\gamma)^2/2]\big)\,ds.
$$
Choose $h>0$ sufficiently small that the rectangle $|\Re s|\le h$, $|\Im s-\gamma|\le h$ contains just the indicated pole. Choose $0<\sigma<h$ so that $\beta\sigma+\sigma^2/2<h^2/4$ and $\sigma<\beta$. Outside the central segment the integral is exponentially small, since $F$ is bounded on the line by absolute Laplace integrability. Move the central segment to $-\sigma$, crossing the pole. The two horizontal sides and the new segment are exponentially small. The residue is a polynomial in $T_0$ of degree $b-1$ with leading coefficient $F_{-b}\beta^{b-1}/(b-1)!$, where $F_{-b}\ne0$ is the leading Laurent coefficient. This contradiction proves (8).

## 5. A feasible perturbation invisible to the first weighted observations

Suppose now that $0<\theta<1/3$. Choose $\eta,\epsilon>0$ small enough that
$$
 \theta(1+\eta)(3/2+\epsilon)<1/2.
$$
Take $K=K_n$ and $k$ from (8). Thus $k\le n^{1/3-\tau}$ for some $\tau>0$. For every $1\le q\le 3k/2$, the actual moment $Y_q^0$ of the prime powers lies at distance at least $cX^2/q^4$ from **both** ends of (4), for some absolute $c>0$ and all sufficiently large $n$. Indeed the cell has length comparable to $X/q^2$, and its middle half contains $\gg X/q^2$ logarithmic mass by
$$
 \psi(y)=y+O(\sqrt y\,\log^2(2y))
$$
under RH. The relative error is $O(q^{3/2}X^{-1/2}\log^2 X)=o(1)$ uniformly here. To obtain this estimate directly, sandwich $\psi(y)$ by forward and backward difference quotients of $I$ in [Integer (4)](https://github.com/HMarcusWH/zeta-23-lean/blob/5dc6dad4bce4b1fe1da777c2675132d31b324e95/research/step4-local-20261212/origin/Integer.md) of step $\sqrt y$. For ordinates at most $\sqrt y$ in absolute value use differentiation of the zero terms and $\sum_{|\Im\rho|\le\sqrt y}|\rho|^{-1}\ll\log^2 y$. For larger ordinates use the absolute tail $\sum_{|\Im\rho|>\sqrt y}|\rho|^{-2}\ll y^{-1/2}\log y$ before differencing. Both follow from the unit-interval zero count.

Put $V_0=c_0 X^2/k^4$ with $c_0>0$ small. Choose real $v_q$ of modulus at most $V_0$, supported on $k<q\le3k/2$ and summing to zero, with
$$
 \sum_q S(q)v_q = V_0\min_b\sum_{k<q\le3k/2}|S(q)-b| .
$$
Use the signs relative to a median, distributing ties to enforce zero sum. Define finite tails and a perturbation
$$
 V_i=\sum_{q\ge i}v_q,\qquad
 Z_r=\sum_{j\ge1}\mu(j)j V_{rj},\qquad
 \Delta Y_r=Z_r-Z_{r+1}.
$$
By divisor inversion, the change in weighted observation $i$ is
$$
 \sum_q T(\lfloor q/i\rfloor)\Delta Y_q=\sum_{m\ge1}m Z_{im}=V_i .
$$
It is zero for $i\le k$. For every $r$ the difference of the tails at $rj$ and $(r+1)j$ is bounded by $jV_0$, so
$$
 |\Delta Y_r|\le V_0\sum_{j\le 3k/(2r)}j^2\ll V_0(k/r)^3.
$$
The changes vanish for $r>3k/2$. In the remaining range the displayed upper is $O(c_0X^2/r^4)$, so $Y_q^0+\Delta Y_q$ satisfies (4) if $c_0$ is sufficiently small. The lift in §2 proves feasibility in the original variables.

The objective gain is exactly
$$
 \sum_q c_q\Delta Y_q= Z_1-4Z_2
     =\sum_i\alpha_i V_i=\sum_q S(q)v_q
     \ \ge\ c_0 X^2 k^{-3/2-\epsilon}.
$$
Since $k\le K^{1+\eta}$ and both $\eta,\epsilon$ may be taken arbitrarily small, this lower and (5)–(7) give the two loss exponents stated in §1. Our parameter choice makes this gain larger than $n^{3/2+\kappa}$ for some $\kappa>0$ eventually. Under RH, $|J(n)|\ll n^{3/2}$ by the same absolutely convergent integrated formula. Thus even the optimum $V(n,K_n)$ exceeds a fixed positive multiple of $n^{3/2+\kappa}$ for all sufficiently large $n$. Taking $n=m^2$ alone forces eventual failure in (2). The alternative of a displaced zero was covered in §3.

## 6. Preserving prime support and rational products

The obstruction for $\theta<1/3$ persists under stronger restrictions. Under RH the supremum of the objective with the following restrictions, minus $J(n)$, is still $n^{2-3\theta/2+o(1)}$.

* $x_d=0$ off prime powers, and $x_{p^r}=x_p$ at every power in range.
* $x_p=\log y_p$ for positive rationals $y_p$, with $y_p=p$ for $p\le\sqrt X$.
* For every $j\le X$,
  $$
  \left|\sum_{d\mid j} x_d-\log j\right|\le 1/\log X .
  $$
* All product observations in (3) remain exactly equal to the original integers after exponentiation.

Indeed, the affected cells have $q\le 3k/2\ll n^{1/3-\tau}$ and therefore contain only indices $d>\sqrt X$ for large $n$. Write $W=X/q^2$. Both the bottom quarter and the top quarter of such a cell contain $\gg W/\log X$ primes. Apply the estimate for $\psi$ in §5 to each quarter, then discard higher prime powers whose total logarithmic mass up to $X/q$ is $O(\sqrt{X/q}\log^2 X)=o(W)$ uniformly in these cells. The crucial ratio is
$$
 \frac{\sqrt{X/q}\log^2 X}{W}
 = \frac{q^{3/2}\log^2 X}{\sqrt X}
 \ll n^{-3\tau/2}\log^2 X\longrightarrow0.
$$
This is where the short-interval prime estimate uses RH and the strict margin below exponent $1/3$.

Rescale the perturbation of §5 by a factor $c_1/\log^2 X$, with a sufficiently small fixed $c_1>0$. Within a cell, transfer mass between the two prime sets, adding the same amount at each prime in the receiving set and removing uniformly over the giving set. The two mean positions differ by $\gg W$, so transferring $O(c_1 W/\log^2 X)$ realizes the prescribed moment change $O(c_1 W^2/\log^2 X)$ with no mass change. Each altered coordinate differs from its original value by at most $1/(2\log X)$ if $c_1$ is small enough. No higher powers of these primes occur in the range. Also each $j\le X$ is divisible by at most one affected prime. Thus the pointwise discrepancy bound holds with room to spare. The loss of two logarithms does not affect the exponent.

To obtain rational $y_p$, the vector of changes is in the kernel of the integer matrix of (3) restricted to the affected primes. This real kernel has a basis consisting of integer vectors by rational elimination and clearing denominators. Approximate the coefficient of each basis vector by an integer multiple of $\log(1+1/B)$ with $B$ a sufficiently large integer, at each fixed $n$. The new changes remain exactly in the kernel. They may be taken close enough to give the required discrepancy and at least half the objective gain. Each new $y_p$ is $p$ times an integer power of $1+1/B$, as required. The upper for the supremum follows from (5)–(7) since the restrictions only reduce the feasible set. This argument makes no claim that the replacements $y_p$ themselves are integers. When RH fails, the actual prime values already force eventual failure of the comparison.

## 7. Integer bases change the threshold

Now require only $y_d=\exp(x_d)\in\mathbb Z_{\ge1}$ at every $d$. Drop all support, repetition and discrepancy conditions of §6. Keep the product equations (3) and allow $K=0$ to mean that only ordinary factorials are observed. Write $V_{\mathbb Z}(n,K)$ for the maximum of the same logarithmic objective. There are finitely many feasible assignments since the mass in every cell fixes the product of its bases, and the original assignment is feasible.

**One weighted observation suffices at the comparison scale.** Unconditionally,
$$
 0\le V_{\mathbb Z}(n,1)-J(n)\ll n^{4/3}.                    \tag{10}
$$
In particular, replacing $P(n,K_n)$ in (2) by $\exp V_{\mathbb Z}(n,1)$ gives an equivalent cofinal criterion for RH. For $K=0$ the analogous criterion fails eventually, even under RH. These are finite optimizations over integer bases. The continuous linear program need not have the same maximum.

To prove (10), exponentiate the mass equalities from §2 and compare valuations at a prime $p$. In each occupied cell,
$$
 \sum_{d\in C_q} v_p(y_d)=
       \#\{r\ge1:p^r\in C_q\}\in\{0,1\}.
$$
Indeed $C_q$ lies in the half-open interval $(X/(q+1),X/q]$, so the ratio of any two indices in that cell is strictly less than two. Distinct powers of a given prime cannot both occur. Nonnegative **integer** valuations thus put each occurrence of $p$ at a single index $d_{p,r}$ in the cell of $p^r$. Different primes may initially share an index. No prime larger than $X$ can occur.

All $d\le\sqrt X$ lie in singleton cells. To see this, $q=\lfloor X/d\rfloor\ge d$ implies $q(d+1)>X$ and $(q+1)(d-1)<X$. Hence $d_{p,r}=p^r$ for every such power. The valuation at $p$ of the sole weighted observation $H_X$ now gives
$$
 \sum_{p^r\le X} T(q(p^r))\,(d_{p,r}-p^r)=0.                 \tag{11}
$$
For $p>X^{1/3}$ there are at most two powers in range. If there are two, the first is at most $\sqrt X$ and is already fixed. Thus (11) fixes every remaining occurrence of that prime. This reasoning does not assume that the index $d_{p,r}$ was itself a prime power.

The objective coefficient varies by at most $3X$ in a cell. Therefore the absolute change from the original objective is bounded by
$$
 3X\sum_{p\le X^{1/3}}\log p
             \left\lfloor\frac{\log X}{\log p}\right\rfloor
 \le 3X\log X\,\pi(X^{1/3})\ll X^{4/3},
$$
using Chebyshev's bound for the number of primes. This proves (10). The conclusion on the cofinal criterion follows just as after (7), with the smaller-order error in (10). With no weighted observation, one can move the entire product of $C_1$ to $d=X$ and keep the other cells unchanged. This gains at least
$$
 \tfrac n2\big(\psi(3n/2)-\psi(n)\big)\gg n^2
$$
by the prime number theorem. That theorem also gives $J(n)=o(n^2)$ by integration. Thus the term at $n=m^2$ alone forces eventual failure.

**Two exact recovery statements.** If the support and repetition conditions $x_d=0$ off prime powers and $x_{p^r}=x_p$ in range are imposed in addition to integrality, $K=1$ forces the original assignment. Indeed every base at a prime $p\le\sqrt X$ is already fixed by a singleton, so every occurrence coming from such primes is fixed by repetition. The larger primes were all fixed above.

Even without those conditions, the weighted rows at dyadic indices $i=1,2,4,\ldots\le\sqrt X$ suffice for exact recovery, using the ordinary factorial observations as before. For a fixed prime the unresolved powers have $p^r>\sqrt X$. Their positive quotients $q_r=\lfloor X/p^r\rfloor<\sqrt X$ decrease by at least a factor two at successive powers. In the analogue of (11) for index $i$ the multiplier is $T(\lfloor q_r/i\rfloor)$. Starting with the largest unresolved quotient, take $i$ to be the largest power of two at most that quotient. The multiplier there equals one and all smaller unresolved quotients have multiplier zero. Subtracting already fixed contributions determines its index. Iterating determines every valuation, hence every base.

These facts quantify the arithmetic information lost when passing to real logarithmic variables. They give no independent proof of (2) or of the integer-base upper on an unbounded sequence.

## 8. Exact checks and their scope

Run [checks.mjs](checks.mjs) with Node.js, passing the path of a checkout of [Encabulator at e4eb516](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/e4eb516643ceeae2cd2cce9cced053bfd22baafe) as its sole argument. With no argument it uses the sibling directory `../repo`. There is no package installation step. At the pinned revision the checks gave 349 product pairs, 297 perturbation sizes, 401 lifted certificates accepted, 401 damaged certificates rejected and 50 separate optimizations.

The first check constructs (1) with integer arithmetic, verifies the factorial divisions and compares its exact ratio to the original product with the product of individual slacks in §2. The second checks the moment perturbation identities, its size estimate and the median gain. Neither finite check tests the uniform asymptotic bounds.

To use the [rational LP checker](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/proof-runtime/domains/certificates.mjs), take one prime $p\le X$ at a time. Replace the log right sides in (3) by the corresponding integer valuations at $p$. A feasible point is $x_d=\mathbf1_{d=p^r,\ r\ge1}$. Write $f_d=4(n-d)_+-(2n-d)_+$, $g_d=R_{q(d)}(t_{q(d)}-d)$. Add the equality $z-\sum_d g_dx_d=0$ with $z\ge0$. The objective $\sum_d f_dx_d+z$ is constant on this enlarged system. In fact, solve the triangular equations
$$
 \sum_{i\in\mathcal Q}u_i\lfloor q/i\rfloor=a_q+t_qR_q
 \qquad(q\in\mathcal Q)
$$
in increasing $q$. The combination of the mass rows with multipliers $u_i$, the weighted rows with multipliers $\alpha_i$, and the added row with multiplier one gives the objective exactly. Negate the objective and multipliers for minimization. Replay at $1\le n\le11$, $1\le K\le n$ sets $z$ to the valuation of the ratio computed from the actual integers. Changing the final dual multiplier to zero must fail.

At $1\le n\le5$ the [planner](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/proof-runtime/domains/linear-program.mjs) also independently optimizes the original valuation problems without the slack variable. These validations concern finite rational systems. The proof of the threshold uses the real relaxation (3). No identification of its optimum with a sum of the separately optimized valuation optima is assumed.
