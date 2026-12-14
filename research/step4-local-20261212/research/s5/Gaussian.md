# Sharp coprimality loss for Gaussian tests on the actual P12 labels

**S5.P12 · Paper argument · 12 December 2026**

A single complex Gaussian, with parameters fixed without zero data, resolves the sign and first-order size of the coprimality correction on a weighted square of the actual complete shells. At fixed smoothing the signed sum admits a strict exponent saving when the displacement is positive. The saving vanishes as the smoothing becomes weaker. The argument also proves a quantitative transport obstruction for every opposite-sign matching on the same labels.

The input is the [native cell definition at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICARound6/PrimeFactorPaths/NativeCells.lean) and the [P12 note in the December continuation](../../advances/study/continuation/P12.md). The weighted square here is a separate statistic. In particular, its asymptotic does not prescribe the sharp-interval correction in the earlier rectangle result (not included) or determine an unweighted cell count.

## 1. Weights, horizons and results

For integer $Z$, let $T=\log Z$, $y=\lceil\log_2 Z\rceil^2$, and $\mu_y(n)=\mu(n)\mathbf1_{p\mid n\Rightarrow p>y}$. Write $L$ for the least power of two strictly exceeding $Z^{99/100}$ and $D$ for the greatest power of two at most $Z+1$. The complete shells partition $[L,D)$. Use
$$
 a=\sup_\rho|\Re\rho-1/2|
$$
over nontrivial zeta zeros. The auxiliary integer $j\ge10^{10}$ indexes this Gaussian test only. The original Green order remains one. Put
$$
 c=1-j^{-1/4},\qquad d=\tfrac14j^{-1/4},\qquad
 b=1+i/2,\qquad v=bT\left(\frac1j+\frac1{\log T}\right),
 \qquad G_v(u)=\frac{\exp(-u^2/(2v))}{\sqrt{2\pi v}},
$$
with principal square root. Let $\chi(x)=\max(0,\min(1,2-|x-c|/d))$ and
$$
 w(n)=n^{-1/2}\chi(\log n/T)G_v(\log n-cT).
$$
Thus the support lies in $[Z^{c-2d},Z^{c+2d}]\subset[L,D)$ for all sufficiently large $Z$ at each fixed $j$. Define
$$
 A=\sum_n\mu_y(n)w(n),\qquad
 C=\sum_{m,n}\mu_y(mn)w(m)\overline{w(n)}.
$$
The second sum is real. It retains precisely the coprime part of the expansion of $|A|^2$. Both coordinates of every pair lie on complete shells. They can lie on different shells.

For a zero $\rho=1/2+z$ with $\delta=\Re z>0$, set
$$
 E_j(z)=c\delta+\frac{\Re(bz^2)}{2j},\qquad
 h_j=\sup\big(\{0\}\cup\{E_j(z):\delta>0\}\big).
$$
Here and below, the zero description computes the rate on paper. Constructing the tests uses only $j,Z$ and the labels.

**Theorem 1.** At each fixed $j$,
$$
 \lim_{Z\to\infty}\frac{\log(1+|A|)}{T}
 =\lim_{Z\to\infty}\frac{\log(1+[C]_+)}{2T}=h_j,\qquad
 0\le h_j\le\left(c-\frac1{4j}\right)a,\qquad
 \lim_{j\to\infty}h_j=a. \tag{1}
$$
In particular there is a strict upper below $ca$ at each fixed $j$ if $a>0$, even measured at the central scale $Z^c$. This does not yield one common saving for unbounded $j$.

**Theorem 2.** Suppose $h_j>0$. Among the right-half zeros realizing $h_j$ choose $\rho_j=1/2+z_j$ with largest $\Re(bz_j^2)$. It is unique as a site, with multiplicity allowed. Write $\beta_j=\Re\rho_j$. Then
$$
 \boxed{1-\frac{C}{|A|^2}
       =(1+o_j(1))\sum_{p>y}p^{-2\beta_j}
       \asymp_j\frac{y^{1-2\beta_j}}{\log y}.} \tag{2}
$$
Here $o_j(1)$ tends to zero as $Z\to\infty$ at fixed $j$. In particular the coprimality correction is eventually strictly positive and of a prescribed order. All squarefree common divisors with two or more prime factors combined contribute only $o_j(|A|^2\sum_{p>y}p^{-2\beta_j})$ even in absolute value after taking each divisibility sum.

For $a>0$, all sufficiently large $j$ have $h_j>0$ and $\beta_j\to1/2+a$, without any attainment hypothesis.

## 2. Why a complex variance and a drift are useful

For $\rho=\beta+i\gamma$ in the right half of the critical strip, the elementary continuation
$$
 \zeta(s)=s/(s-1)-s\int_1^\infty \{x\}x^{-s-1}\,dx
$$
gives $|\rho-1|\ge\beta$ at a zero. Consequently $\gamma^2\ge2\delta$, where $\delta=\beta-1/2\in(0,1/2)$. In particular $|\gamma|\ge2\delta$. Hence
$$
 B(z)=\Re(bz^2)=\delta^2-\gamma^2-\delta\gamma
 \le-\gamma^2/4\le-\delta/2.
$$
This proves the upper inequality in (1). For each fixed right-half zero, $E_j(z)\to\delta$, proving the last limit by symmetry. A positive supremum at fixed $j$ is a maximum because $B(z)\to-\infty$ as $|\gamma|\to\infty$. Also $h_j\le c(\beta_j-1/2)\le ca$, proving the assertion about $\beta_j$.

At any given $\delta$, a negative ordinate scores strictly higher than its conjugate, and $B(\delta-i|\gamma|)$ decreases strictly with $|\gamma|\ge2\delta$. Thus among maximizers, equality of $B$ would force equality of $\delta$ and then equality of sites. On any fixed finite list containing the winning site the real exponents
$$
 T E_j(z)+\frac{T}{2\log T}B(z) \tag{3}
$$
therefore separate the winner from every competitor by $\gg_j T/\log T$ for all large $T$. A real variance would leave conjugates tied. The small drift in (3) will dominate the growing finite Euler products, including at a tie in the leading score.

## 3. Exact two-variable arithmetic

The Dirichlet series of $\mu_y$ is
$$
 F_y(s)=\frac{P_y(s)}{\zeta(s)},\qquad
 P_y(s)=\prod_{p\le y}(1-p^{-s})^{-1}.
$$
Introduce the polynomial in $u$
$$
 C(u)=\sum_{m,n}\mu_y(m)\mu_y(n)w(m)\overline{w(n)}
               (1-u)^{\omega((m,n))},
$$
where $\omega$ counts distinct prime factors and the exponent zero gives 1. Then $C(0)=|A|^2,\ C(1)=C$. Expanding the last factor gives exactly
$$
 C(u)=\sum_{\substack{q\ {\mathrm{squarefree}}\\p\mid q\Rightarrow p>y}}
          (-u)^{\omega(q)}|A_q|^2,
 \qquad A_q=\sum_{n:\ q\mid n}\mu_y(n)w(n). \tag{4}
$$
The absolute size of the coefficient at degree $r$ is precisely the sum of $|A_q|^2$ for $\omega(q)=r$. This positivity will let us control the composite correction.

On $\Re s,\Re t>1$ the corresponding double Dirichlet series factors as
$$
 F_y(s)F_y(t) R_y(s,t;u),\qquad
 R_y(s,t;u)=\prod_{p>y}\left(1-u\frac{p^{-s-t}}{(1-p^{-s})(1-p^{-t})}\right). \tag{5}
$$
Indeed at $p>y$ the local polynomial is $1-p^{-s}-p^{-t}+(1-u)p^{-s-t}$. The factor $R_y$ converges absolutely and locally uniformly on $\Re s,\Re t>1/2$, uniformly for $|u|\le2$. On each strip $\Re s\ge1/2+\eta$, $0<\eta<1/2$ fixed, the elementary integer sum gives
$$
 |\log P_y(s)|\ll_\eta y^{1/2-\eta}=O_\eta(T^{1-2\eta}).
$$
The Euler logarithm is unambiguous through its power series. In particular this estimate controls both the product and its inverse. Each fixed derivative of the logarithm of positive order $r$ costs at most an additional factor $O_{\eta,r}((\log y)^r)$, by the geometric series on each prime. These losses are $o(T/\log T)$ at fixed $\eta$.

## 4. Mellin evaluation, including all tails

For this section extend $w$ to all integers by omitting $\chi$. This changes $A,C(u)$ by $O_j(e^{-10T})$, uniformly for $|u|\le2$. Here are explicit margins. Write $\nu=1/j+1/\log T$, so eventually $\nu\le2/j$. For $x=\log n-cT$ the Gaussian modulus is at most $O_j(1)\exp(-2x^2/(5\nu T))$. On $|x|\ge dT$, half this exponential saves $\exp(-\sqrt j\,T/160)$. The other half times $n^{1/2}$ is summable with total $O_j(e^{3T})$ by grouping into unit intervals of $\log n$ and completing the square with linear coefficient $3/2$. This supplies enough total cost for the double sum since $|(1-u)^{\omega((m,n))}|\le3^{\omega((m,n))}\le mn$ when $\mu_y(m)\mu_y(n)\ne0$ and $Z$ is large.

Write $z=s-1/2$ and let
$$
 K(s)=\exp(cTz+vz^2/2),\qquad K^*(s)=\overline{K(\bar s)}.
$$
Fourier inversion of a Gaussian and a vertical line shift give
$$
 A=\frac1{2\pi i}\int_{(2)}F_y(s)K(s)\,ds+O_j(e^{-10T}).
$$
The same inversion gives $C(u)$ by integrating (5) against $K(s)K^*(t)$ over the two lines at 2, up to the same error. Absolute convergence there permits every interchange. For complex $v$ with positive real part the Gaussian identity follows also by analytic continuation in $v$ from positive real variance.

Choose a fixed $R>30\sqrt j$ avoiding zero ordinates. For $1/2\le\Re s\le2$ and $|\Im s|\ge R$, both kernels have modulus at most $\exp((3/2-|\Im s|^2/(4j))T)$. The original tails and horizontal edges of the rectangle through height $R$ are exponentially negligible. Indeed the reciprocal zeta function is bounded on these fixed horizontal edges, the Euler factors on strips to the right of $1/2$ cost $e^{o(T)}$, and the other original vertical integral costs at most $e^{2T}$ in absolute norm. The same estimates permit both contours to be shifted within those finite rectangles. One can expand the two one-variable residue operators successively. On the horizontal remainder in either variable the other variable may still be integrated on its original line, or estimated by the finitely many residues and vertical integral below.

Shift to $\Re s=1/2+\eta$, avoiding real parts of zeros in the rectangle. On that line the real exponent of either kernel divided by $T$ is at most $c\eta+5\nu\eta^2/8$, by completing the square. For $h_j=0$ take $\eta$ arbitrarily small. The finitely many residues have exponential rate at most zero, even after the $o(T)$ costs of multiplicity, drift and $P_y$. Terms on the shifted lines then prove $|A|,|C(u)|\ll_{j,\epsilon}Z^\epsilon$ for each $\epsilon>0$. For $h_j>0$ fix $\eta$ small enough to include the winner and make this line cost less than $h_j/3$. In the second variable the winner is its conjugate.

Let $\rho=\rho_j$ with multiplicity $r$ and put
$$
 M=\mathop{\mathrm{Res}}_{s=\rho}F_y(s)K(s).
$$
The leading term is
$$
 M=\frac{r P_y(\rho)K(\rho)}{\zeta^{(r)}(\rho)}
       [T(c+b\nu z_j)]^{r-1}(1+o_j(1)). \tag{6}
$$
To see this, write $1/\zeta(s)=(s-\rho)^{-r}H(s)$ with $H(\rho)=r!/\zeta^{(r)}(\rho)$. In the $(r-1)$st derivative, each lost derivative on the exponential costs a factor $T^{-1}$ relative to the leading term. A derivative on $P_y$ costs at most $o(T)$ per order after removing $P_y(\rho)$, by the logarithmic estimates in §3 and the product rule. The derivative $c+b\nu z_j$ stays bounded away from zero because $\Re z_j>0$ whereas $\Re(-c/(b\nu))<0$. These facts give (6), and more generally
$$
 \left|\mathop{\mathrm{Res}}_{s=\rho}(s-\rho)^kF_y(s)K(s)\right|
 \ll_j |M|T^{-k}\qquad(0\le k<r). \tag{7}
$$
The count of all competing sites is fixed before $T$. By (3), the $P_y$ estimates and the gap to the shifted line,
$$
 A=M\big(1+O_j(e^{-\epsilon_j T/\log T})\big),\qquad
 |M|=Z^{h_j+o_j(1)}
$$
for some $\epsilon_j>0$. No zero simplicity or global maximum of the real parts has been used.

## 5. The first surviving correction

For the double integral with $h_j>0$ all terms except the double residue at $(\rho,\bar\rho)$ contribute $O_j(|M|^2e^{-\epsilon'_j T/\log T})$ for some $\epsilon'_j>0$, by the same separation. All fixed derivatives of $R_y$ in the residue estimates are bounded on neighborhoods of the finite list, uniformly in $y$ and $|u|\le2$. For the leading double residue expand $R_y$ around $(\rho,\bar\rho)$. Its constant term multiplies $|M|^2$ exactly. Put $\beta=\beta_j$. On the polydisc of radii $1/\log y$ one has
$$
 |R_y-1|\ll_j\sum_{n>y} n^{-2\beta+2/\log y}
 \ll_j y^{1-2\beta}.
$$
Cauchy's estimate makes the coefficient of bidegree $(k,\ell)\ne(0,0)$ at most $O_j(y^{1-2\beta}(\log y)^{k+\ell})$. By (7) only $k,\ell<r$ matter. Thus uniformly for $|u|\le2$,
$$
 \frac{C(u)}{|A|^2}=R_y(\rho,\bar\rho;u)
   +O_j\!\left(y^{1-2\beta}\frac{\log y}{T}
                          +e^{-\epsilon'_j T/\log T}\right). \tag{8}
$$

Write $P=\sum_{p>y}p^{-2\beta}$. One has $P\asymp_j y^{1-2\beta}/\log y$ by the Chebyshev prime bounds on geometric blocks. For the lower bound choose a sufficiently large fixed $K$ so that $\pi(Ky)-\pi(y)\gg y/\log y$. The two Chebyshev bounds follow by bounding $\binom{2n}{n}$ above by $4^n$ and below by $4^n/(2n+1)$. For the lower prime count each prime power contribution is at most $2n$, by the floor expansion of the binomial valuation. For the upper count each prime in $(n,2n]$ contributes at least $n$, then sum over dyadic blocks.

At the leading point the local correction is $p^{-2\beta}/|1-p^{-\rho}|^2$. It follows that
$$
 R_y(\rho,\bar\rho;u)=1-uP+O_j(P y^{-\beta}+P^2).
$$
The error in (8) is $o_j(P)$. At $u=1$ this proves (2) and the remaining rate claim in (1). Taking the linear coefficient in $u$ by Cauchy's formula and using (4) gives $\sum_{p>y}|A_p|^2=(1+o_j(1))P|A|^2$. At $u=-1$ all terms of (4) are nonnegative. Subtracting the constant and the linear contribution proves the claimed absolute bound for composites.

## 5.1. A uniform calculation through a growing number of shared primes

The same argument controls much smaller layers than (2). For $h_j>0$, any integer $K=K(Z)=o(T/(\log T)^2)$, and uniformly for $1\le k\le K$,
$$
 \boxed{\quad
 \sum_{\substack{q\ {\mathrm{squarefree}}\\ \omega(q)=k}}
       \frac{|A_q|^2}{|A|^2}=(1+o_j(1))\frac{P^k}{k!}.
 \quad} \tag{11}
$$
In this formula $A_q=0$ if $q$ has a prime at most $y$. These are signed sums squared **after** imposing divisibility, with all signs and repeated prime exclusions as in (4). A pair sharing $r$ distinct primes occurs $\binom{r}{k}$ times at degree $k$.

To prove this claim, take the coefficient at degree $k$ before estimating the leading double residue. Nonleading contour terms are bounded in modulus by $O_j(e^{-\epsilon'_j T/\log T})$ after division by $|A|^2$, by Cauchy's formula on $|u|=1$. This error is $o_j(P^k/k!)$ uniformly in the stated range since $\log(k!/P^k)=O_j(k\log T)=o(T/\log T)$.

With the sign $(-1)^k$ removed, the coefficient in the leading Euler product is the elementary symmetric sum of degree $k$ in
$$
 a_p=\frac{p^{-2\beta}}{|1-p^{-\rho}|^2},\qquad p>y.
$$
Write $P'=\sum a_p=P(1+O_j(y^{-\beta}))$. In the ordered expansion of $(P')^k$, tuples with any repeated prime have proportion at most $\binom{k}{2}\max_p a_p/P'=O_j(k^2\log y/y)=o_j(1)$. Also $k y^{-\beta}=o_j(1)$. The coefficient is consequently $(1+o_j(1))P^k/k!$.

For derivatives use the polydisc about $(\rho,\bar\rho)$ with radii $r_0=1/(k\log y)$. There the absolute sum of the local factors multiplying $u$ inside (5) is at most
$$
 (1+O_j(y^{-\beta}))\sum_{p>y} p^{-2\beta+2r_0}
 \le P(1+O_j(1/k+y^{-\beta})).
$$
Indeed $p^{2r_0}-1\le 2r_0(\log p)p^{2r_0}$ and the dyadic Chebyshev bound gives $\sum_{p>y}(\log p)p^{-2\beta+2r_0}\ll_j y^{1-2\beta}$, because $y^{2r_0}\le e^2$. Raising to the $k$th power and dividing by $k!$ bounds the analytic coefficient throughout the polydisc by $O_j(P^k/k!)$. By Cauchy's estimates and (7), the nonconstant Taylor terms in the residue therefore have total relative cost $O_j(k\log y/T)=o_j(1)$. This proves (11). The direct error term in (8) alone would not have justified division by $P^k/k!$.


## 6. A consequence for every opposite-sign matching

For each shell $[V,2V)$ the function $\sqrt V\,w(Vx)$ on $1\le x\le2$ has supremum and Lipschitz constant $O_j(1)$, by the Gaussian derivative formula $G'_v(x)=-xG_v(x)/v$ and the Lipschitz cap. Choose any set of disjoint opposite-sign pairs within individual shells. Denote the paired labels in each shell by $(m,n)$ and the number of unpaired labels of either sign there by $U_V$. The triangle inequality gives
$$
 |A|\ll_j\sum_V\left(\frac{U_V}{\sqrt V}
             +\frac1{V^{3/2}}\sum_{(m,n)}|m-n|\right). \tag{9}
$$
Thus if $h_j>0$, the right side must be at least $Z^{h_j-o_j(1)}$ for **every** such matching at **every** sufficiently late horizon. Labels of both signs, including each spent donor, are charged once. This uses first moments of actual distances, so for a sparse group of $N$ pairs at distance at most $H$ it costs $NH/V^{3/2}$, a factor $\sqrt{N/V}$ times the square-root cost $\sqrt N H/V$ before subpower factors.

One more version needs a single sign only. Let $U_{V,\sigma}$ count unpaired labels of one fixed polarity $\sigma$. There is a smooth positive weight dominating $|w|$ on all the complete shells whose total signed pairing is subpower. Here are details so the positivity argument does not assume cancellation of the unsmoothed labels.

Put $F(x)=(4\pi^2x^4-6\pi x^2)e^{-\pi x^2}$ and $W(v_0)=\sum_{n\ge1}F(nv_0)$. Gaussian Poisson summation, differentiated by $(v_0\partial_{v_0})(v_0\partial_{v_0}+1)$, gives $W(v_0)=v_0^{-1}W(1/v_0)$. The operator kills the omitted constant and is invariant under that inversion. Since $F(x)>0$ for $x\ge1$, $W$ is positive everywhere and has Gaussian decay up to powers at both ends, as does its logarithmic derivative in the sense $v_0 W'(v_0)$. Use
$$
 B(n)=K\sum_{\substack{b_0\ \mathrm{dyadic}\\
           Z^{c-2d}/2\le b_0\le Z^{c+2d}}}
                 b_0^{-1/2}W(n/b_0).
$$
A sufficiently large fixed $K$ gives $B(n)\ge |w(n)|$ on $[L,D)$ eventually, by taking $b_0\le n<2b_0$ wherever the cap is nonzero. The scaled Lipschitz and supremum bounds hold by the two Gaussian tails and a geometric sum. Divisor inversion gives
$$
 b_0^{-1/2}\sum_{n\ge1}\mu_y(n)W(n/b_0)
 =b_0^{-1/2}\sum_{m:\ p\mid m\Rightarrow p\le y}F(m/b_0)
 \ll\prod_{p\le y}(1-p^{-1/2})^{-1}=Z^{o(1)} .
$$
Here $\sqrt{x}|F(x)|$ is bounded, and the final product estimate follows from the Chebyshev upper bound by summing $p^{-1/2}$. Omitting $n<L$ and $n\ge D$ costs less than any inverse power because the $b_0$ are a fixed power away from both boundaries. Thus $B$ has total signed pairing $Z^{o(1)}$ as an upper bound.

For $\ell=0,1,2$ let $B_\ell=B+\Re(e^{2\pi i\ell/3}w)$. Each weight is nonnegative. For either chosen sign one of their signed pairings, multiplied by $\sigma$, is at least $|A|/2-O(Z^{o(1)})$ by the three equally spaced phases. Opposite pairs cost their distances as above. Unpaired labels of sign $-\sigma$ have nonpositive contribution and may be dropped in an upper bound. This proves
$$
 |A|\ll_j Z^{o(1)}
  +\sum_V\left(\frac{U_{V,\sigma}}{\sqrt V}
             +\frac1{V^{3/2}}\sum_{(m,n)}|m-n|\right). \tag{10}
$$
The estimate is uniform over the chosen matching and either sign. For example, a family with $U_{V,\sigma}\le V^{1/2+o(1)}$ and $\sum |m-n|\le V^{3/2+o(1)}$ in each complete shell at arbitrarily late common horizons would imply $a=0$. No such matching has been proved.

## 7. Exact boundary of the result

The statistic is computed from the actual finite labels and original roughness threshold. The proof uses analytic continuation of their Dirichlet series. It gives the first term of the coprimality loss **after Gaussian weighting**, where the two-variable Euler product and its derivatives can be controlled. It leaves the sharp common-shell interval problem, the direct retained signed S5 estimate and a uniform contraction open. A fixed Gaussian cannot supply that contraction because its rate approaches the full displacement as $j$ grows. These claims are paper arguments without a Lean receipt.
