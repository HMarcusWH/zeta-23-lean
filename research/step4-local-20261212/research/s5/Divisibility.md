# Exact contraction on the sharp divisibility layers of P12

**S5.P12 · Paper argument · 12 December 2026**

On the original coarse cells and at the original roughness threshold one can evaluate the logarithmic size of both signs of the energy after imposing **any** rough squarefree divisibility condition, uniformly in its modulus. This gives an exact saving for the full contribution from large common divisors and from each positive fraction of the possible number of marked primes. No Gaussian averaging is applied to the measured cell counts.

## 1. Statement

Use the [native cells](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICARound6/PrimeFactorPaths/NativeCells.lean) and [P12 appendix and S5 §6](../../advances/study/continuation/P12.md). Put $T=\log Z$, $y=\lceil\log_2 Z\rceil^2$, $s=\lceil\sqrt{\lfloor\log_2 Z\rfloor}\rceil$, $\mu_y(n)=\mu(n)\mathbf1_{p\mid n\Rightarrow p>y}$. Let $a=\sup_\rho|\Re\rho-1/2|$ over nontrivial zeta zeros.

Use all dyadic shells $[V,2V)$ with $V=2^j>Z^{99/100}$ and $2V\le Z+1$, whose union is $[L,D)$. Use all aligned cells $J$ at depths $k\ge0$, $2k<j-s$, of width $V2^{-s-k}$ in each such shell, with $w_J=1/(V2^k)$. Call $q$ admissible if $1\le q\le Z$, $q$ squarefree and all its prime factors exceed $y$. Include $q=1$. Define
$$
 f_{J,q}=\sum_{\substack{n\in J\\q\mid n}}\mu_y(n),
 \qquad E_{\sigma,q}=\sum_J w_J[\sigma f_{J,q}]_+^2,\qquad
 E_q=E_{+,q}+E_{-,q}.
$$
The case $q=1$ is the original unmarked energy. The marked case uses precisely the same cells. There is no replacement of the grid by a smaller-horizon grid.

**Uniform theorem.** For both polarities and uniformly over all admissible $q$,
$$
 \log(1+qE_{\sigma,q})=2a\log(Z/q)+o(\log Z).
 \tag{1}
$$

**Consequences.** For each fixed $0\le\theta<1$ and either polarity,
$$
 \lim_{Z\to\infty}\frac1T\log\left(1+
          \sum_{\substack{q\ {\mathrm{admissible}}\\q\ge Z^\theta}} E_{\sigma,q}
           \right)=2(1-\theta)a. \tag{2}
$$
For each fixed $0\le\lambda<1/2$ and $r=\lfloor\lambda T/\log T\rfloor$,
$$
 \lim_{Z\to\infty}\frac1T\log\left(1+
          Z^\lambda\sum_{\substack{q\ {\mathrm{admissible}}\\\omega(q)=r}} E_{\sigma,q}
           \right)=2(1-2\lambda)a. \tag{3}
$$
In particular at $a>0$ the unnormalized sum in (3) is $Z^{2a-(1+4a)\lambda+o(1)}$, even if the exponent is negative. At $a=0$ we obtain the upper $Z^{-\lambda+o(1)}$ for that sum. The proofs also work for the sum of the two signs.

The meaning for actual partner terms follows by expansion. With $u$ an indeterminate,
$$
 \sum_J w_J\sum_{m,n\in J}\mu_y(m)\mu_y(n)(1-u)^{\omega((m,n))}
   =\sum_{q\ {\mathrm{admissible}}}(-u)^{\omega(q)}E_q. \tag{4}
$$
This includes the diagonal. At $u=0$ one has raw energy, and at $u=1$ the left side is the coprime sum $\sum_J w_J\sum_{m,n\in J}\mu_y(mn)$. Thus (3) evaluates the magnitude of an actual coefficient of the signed pair polynomial. The sum in (2) with both signs bounds the absolute contribution of all large-$q$ terms to inclusion-exclusion. It counts divisibility marks with multiplicity and is not an indicator of a large gcd.

## 2. Upper bound with all small primes left in place

Write $\mathcal S_{y,q}$ for integers supported on primes at most $y$ or dividing $q$, with arbitrary multiplicities. Uniformly,
$$
 U_q=\sum_{d\in\mathcal S_{y,q}}d^{-1/2}
 \le\exp\left(O\left(\frac{\sqrt y}{\log y}+\sqrt{\log(2Z)}\right)\right)
 =Z^{o(1)} .
$$
For the first part use the Chebyshev prime bound and partial summation. For the other part order the at most $\log_2 Z$ distinct primes. The logarithm of each local factor is $O(p^{-1/2})$.

The identity $\mu_y(qn)=\mu(q)\mu(n)\mathbf1_{n\text{ has no prime in }\mathcal S_{y,q}}$ means that the latter restricted Möbius sequence without the factor $\mu(q)$ is exactly $\mu*\mathbf1_{\mathcal S_{y,q}}$. By the ordinary bound $\sum_{n\le x}\mu(n)\ll_\epsilon x^{1/2+a+\epsilon}$ from S5 §6, its prefix is at most $Z^{o(1)}x^{1/2+a}$ in modulus for $1\le x\le Z$. This input uses the definition of the zero supremum, with no strict improvement of it. Consequently
$$
 |f_{J,q}|\le Z^{o(1)}(2V/q)^{1/2+a}.
$$
If $q\ge2V$ the count vanishes. There are $2^{s+k}$ cells at depth $k$ and $O((\log Z)^2)$ shell-depth choices. Multiplying by the weight and summing yields
$$
 E_{\sigma,q}\le Z^{o(1)}q^{-1}(Z/q)^{2a}. \tag{5}
$$
All $o(1)$ terms in these inequalities are uniform in $q$.

## 3. One-sided tests on the original grid

For a nonnegative test $w$ with $\sqrt V\,w(Vx)$ bounded by $K$ in supremum and Lipschitz constant on each $1\le x<2$, the ordinary cell-minimum argument now gives
$$
 \sigma\sum_{\substack{L\le n<D\\q\mid n}}\mu_y(n)w(n)
 \le K Z^{o(1)}\left(\sqrt{E_{\sigma,q}}+q^{-1}\right). \tag{6}
$$
Take the minimum on the actual occupied marked labels at every base and the increase over the parent minimum at every descendant. These coefficients are nonnegative. Per shell their squared sum divided termwise by $w_J$ is at most $K^2 2^s$ at depth zero and $4K^2 2^{-s}$ per positive depth, by the scaled Lipschitz bound. Weighted Cauchy–Schwarz gives the first term. The final cell has width at most $2\sqrt V$, so each label's error is at most $2K/V$. There are at most $2V/q$ multiples in a shell, including when $q>\sqrt V$. This yields the second term with its crucial $q^{-1}$.

Set $B=Z^{0.995}$, $X=Z/T^2$. For any real or complex test of the same regularity supported on $[B,X]$ we claim
$$
 \left|\sum_{\substack{L\le n<D\\q\mid n}}\mu_y(n)w(n)\right|
 \le K Z^{o(1)}\left(\sqrt{E_{\sigma,q}}+q^{-1/2}\right). \tag{7}
$$
Use the P12 kernel $F(u)=(4\pi^2u^4-6\pi u^2)e^{-\pi u^2}$, $W(v)=\sum_{l\ge1}F(lv)$. Applying $(v\partial_v)(v\partial_v+1)$ to Gaussian Poisson summation gives $W(v)=v^{-1}W(1/v)$, hence positivity and rapid decay at both ends since $F$ is positive on $[1,\infty)$. For every dyadic $b\in[B/2,X]$,
$$
 b^{-1/2}\sum_{q\mid n}\mu_y(n)W(n/b)
 =\mu(q)b^{-1/2}\sum_{d\in\mathcal S_{y,q}}F(qd/b)
 \ll q^{-1/2}U_q. \tag{8}
$$
This is divisor inversion on writing $n=qr$. The bound uses $\sup_{u>0}\sqrt u|F(u)|<\infty$. Truncation to $[L,D)$ costs $O_N(Z^{-N})$ by the Gaussian tails, uniformly by summing over all integers. The sum over these $b$ of the weights on the left dominates a fixed positive multiple of $n^{-1/2}$ on $[B,X]$. Its scaled Lipschitz bounds are $O(\log Z)$ by decay of $W,vW'$. Apply (6) to a sufficiently large multiple of that sum times $K$, plus and minus each real component of $w$, using (8) to remove the added term. This gives (7).

## 4. A lower bound uniform at every power-separated modulus

Fix $0<\tau<1$ and $q\le Z^{1-\tau}$. If $a>0$, choose any fixed right-half zero $\rho$ with $\beta=\Re\rho>1/2$. Let $\eta$ be smooth, one on $[0,1/2]$, zero above one. Put
$$
 \Phi(u)=(u\partial_u+1)(u^{-\rho}\eta(u)),\qquad
 W_\rho(v)=\sum_{l\ge1}\Phi(lv).
$$
This is the P12 appendix test. To recall why it is flat at zero, its Mellin transform on $\Re z>1$ is $\zeta(z)(1-z)\int_0^1u^{z-\rho-1}\eta(u)\,du$. The possible poles at $1,\rho$ cancel. Integrating the cutoff by parts gives rapid vertical decay on fixed strips after that cancellation. Mellin inversion and polynomial vertical growth of zeta on fixed strips then give $W_\rho(v),v W_\rho'(v)=O_{\rho,N}(v^N)$ for every fixed $N$. The test vanishes for $v\ge1$.

Use in (7) the function $X^{-1/2}W_\rho(n/X)$ cut off smoothly below $B$, unchanged from $2B$ onward. This has $K=O_\rho(1)$, and restoring the part below $2B$ in the full pairing costs $O_{\rho,N}(Z^{-N})$ for each fixed $N$ by flatness. The exact full sum is
$$
\begin{aligned}
 X^{-1/2}\sum_{q\mid n}\mu_y(n)W_\rho(n/X)
 &=\mu(q)X^{-1/2}\sum_{d\in\mathcal S_{y,q}}\Phi(qd/X)\\
 &=\mu(q)(1-\rho)q^{-1/2}(X/q)^{\rho-1/2}
          \prod_{p\le y\ {\mathrm{or}}\ p\mid q}(1-p^{-\rho})^{-1}
          +O_\rho(q^{-1/2}U_q).
\end{aligned} \tag{9}
$$
For $d>X/(2q)$ each term of the replacement error is $O_\rho(q^{-1/2}d^{-1/2})$. The product has modulus at least $U_q^{-1}$ since $(1+p^{-\beta})^{-1}\ge1-p^{-1/2}$. The factor $(X/q)^{\beta-1/2}$ grows by a fixed positive power uniformly in this range. Thus (7) forces
$$
 qE_{\sigma,q}\ \ge\ Z^{-o(1)}(Z/q)^{2\beta-1}
 \qquad(q\le Z^{1-\tau}). \tag{10}
$$
This uses the actual same-polarity cells even if $\mu(q)=-1$, since the complex test in (7) already controls both signs. The fixed zero may approach the real-part supremum after the uniform lower limit. For $q>Z^{1-\tau}$ the target $2a\log(Z/q)$ is bounded by $2a\tau T$ and $\log(1+qE_{\sigma,q})$ is nonnegative. Let $\tau$ decrease to zero. This proves (1), including $a=0$ by (5).

## 5. Counting the whole layers

For (2), sum (5) over $q\ge Z^\theta$ and use the harmonic series. For $0<\theta<1$ there are $\gg Z^\theta/\log Z$ primes in $[Z^\theta,KZ^\theta]$ with a sufficiently large fixed $K$ by the Chebyshev bounds. All are admissible eventually. Use (10) for those primes, take the supremum over fixed right-half zeros and handle $\theta=0$ by $q=1$. This proves (2).

For (3) first let $\lambda>0$. By (5) and the elementary symmetric sum bound the layer is at most
$$
 Z^{2a+o(1)}\frac1{r!}
       \left(\sum_{y<p\le Z}p^{-1-2a}\right)^r
 \le Z^{2a+o(1)}\frac{(y^{-2a}O(\log\log Z))^r}{r!}.
$$
The second bound uses $\sum_{p\le Z}1/p\ll\log\log Z$ by dyadic Chebyshev. Now $\log(r!)=\lambda T+o(T)$ and $r\log y=2\lambda T+o(T)$, proving the upper. For the lower, form $q$ from $r$ distinct primes in $(y,Ky]$. There are at least $M\gg y/\log y$ such primes. Thus $\binom{M}{r}\ge(M/r)^r=Z^{\lambda+o(1)}$ choices in the lower-bound sense, each with $q=Z^{2\lambda+o(1)}$. They are admissible and lie below $Z^{1-\tau}$ for fixed small enough $\tau>0$. Apply (10), summing over those choices. With a fixed zero this yields exponent $\lambda-2\lambda+(1-2\lambda)(2\beta-1)$ for the unnormalized layer. Taking the supremum proves the result when $a>0$. At $a=0$ nonnegativity in (3) suffices. For $\lambda=0$ there is only $q=1$.

For any fixed $0<\lambda<1/2$, the total of **all** layers of order at least $\lfloor\lambda T/\log T\rfloor$ obeys the same upper exponent before normalization. The factorial majorants have successive ratio bounded by $O(\log\log Z)/r=o(1)$ there. Thus for $\lambda>1/3$ the entire unnormalized tail is power-small in absolute size for every possible $a\le1/2$, since $2a-(1+4a)\lambda\le1-3\lambda<0$.

## 6. What remains

These estimates control sums on the sharp original grid, including all deep divisibility corrections. They do not prove cancellation among terms with few marked primes, the coprime remainder, or a power saving for the unmarked signed combination. In particular (1) at $q=1$ retains the full rate. No Lean compilation is claimed.
