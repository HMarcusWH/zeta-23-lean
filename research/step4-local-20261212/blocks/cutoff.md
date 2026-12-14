# An explicit cutoff at the accumulation point of the boundary zeros

The construction uses the actual zeta boundary data. It handles arbitrary multiplicities and infinitely many zeros tending to $z=1$. The key estimate is a product comparison on the disk radius, where the vertical shift in the half-plane is much smaller than the horizontal shift. An additional analytic multiplier suppresses the small arc at $1$. The polynomial has degree below $M$ and uses one reciprocal, one radial dilation and one coefficient cutoff.

**Result.** Write $D$ for the sum of right-hand logarithmic displacements in [Prediction §1](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/local/proofs/Prediction.md#L7-L30) and $A_M$ for its ordinary positive determinant approximation. Unconditionally,
$$
 \sqrt{\frac{\log M}{M}}\ll A_M-D\ll\frac{\log^2 M}{\sqrt M},
 \qquad A_M-D=M^{-1/2+o(1)}.
$$
The same construction gives a common polynomial for the approximation problem in Blocks, with total error at most
$$
 k\big(1-e^{-2D}+O(\log^2 M/\sqrt M)\big).
$$
The limiting error per shift in this bound is optimal in the full Hardy norm. The finite section can behave differently. The argument does not prove $D=0$.

## 1. Boundary data and the polynomial

Keep the Cayley parameter $a=10$ fixed. Use
$$
 w=a\frac{1+z}{1-z},\qquad z(w)=\frac{w-a}{w+a},\qquad
 s=\tfrac12+w,\qquad F(z)=\frac{s-1}{s}\zeta(s).
$$
Let $dm$ be normalized circle measure. From [Prediction §§2–3](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/local/proofs/Prediction.md#L59-L108), $F\in H^2$, $f_0=F(0)>0$, and
$$
 \int\log|F|\,dm=\log f_0+D,\qquad
 D=\sum_{\Re w_\rho>0} -\log|z(w_\rho)|,\qquad w_\rho=\rho-\tfrac12 ,
$$
with multiplicities throughout. Define from the boundary alone
$$
 H(z)=\exp\int_{|\lambda|=1}
       \frac{\lambda+z}{\lambda-z}\log|F(\lambda)|\,dm(\lambda),
 \qquad G(z)=1/H(z),\qquad
 \beta=f_0 G(0)=e^{-D}.
$$
On the circle the logarithm in this integral is just $\log|\zeta(1/2+it)|$ at $w=it$. The notation $H$ here denotes the outer factor. Its connection with the possible interior Blaschke product $B$ is
$$
 F=BH,\qquad B(0)=\beta,\qquad |B|=1\ \text{almost everywhere on the circle}. \tag{1}
$$
In particular $G$ is **not** assumed to be the reciprocal of $F$.

To check (1), form the Blaschke product normalized positive at zero with the disk zeros of $F$. It converges by the finite sum defining $D$ and extends across compact boundary arcs away from $1$ since its zeros can accumulate only there. Finite inner divisions preserve the $H^2$ norm, so $F/B$ is in $H^2$ by passing to each interior circle. Its log modulus is harmonic and has the indicated boundary values. The Poisson majorization of this log modulus follows by taking the limit from smaller circles, using uniform integrability of the positive logarithms by $H^2$ and Fatou on the negative part. At zero equality holds by the identity for $D$. The nonnegative harmonic difference thus vanishes everywhere. Positivity at zero fixes the factor of modulus one. This proves (1), including absence of an extra singular inner factor.

For large $M$ put
$$
 \ell=\log M,\qquad \tau=10^4\ell^2/M,\quad
 r=e^{-\tau},\quad d=\sqrt{\tau},\quad R=1-d,\quad L=1000\ell.
$$
Define the multiplier and the untruncated candidate
$$
 W_M(z)=\exp\left(-Ld\left(\frac{1+Rz}{1-Rz}-1\right)\right),
 \qquad U_M(z)=W_M(z)G(rz).
$$
Take the smooth real cutoff $\chi$ of [Blocks](Blocks.tex#L147-L164), equal to one up to $1/3$ and zero from $2/3$ onwards. Define
$$
 P_M(z)=\sum_{j<M}\chi(j/M)[z^j]U_M(z)\,z^j,\qquad Q_M=\beta P_M .
$$
All ingredients can be specified without listing interior or boundary zeros. The required estimates are
$$
 \boxed{\quad
 \|1-HP_M\|_2^2=\|B-FP_M\|_2^2\ll\ell^2 M^{-1/2},\qquad
 \|1-FQ_M\|_2^2=1-\beta^2+\beta^2\|1-HP_M\|_2^2 .
 \quad} \tag{2}
$$
The second equality is exact. Indeed $1-\beta B$ is orthogonal to $BH^2$ since $B(0)=\beta$ is real. This also proves the lower bound $1-\beta^2$ for the squared full-norm residual of every polynomial.

## 2. A comparison on radial segments

Write $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$ and
$$
 \Psi(w)=\frac{\xi(1/2+w)}{B(z(w))},\qquad
 H(z(w))=A(s)\Psi(w),\qquad
 A(s)=\frac{2\pi^{s/2}}{s^2\Gamma(s/2)} .
$$
For each positive ordinate take **all** centered sites $\delta+i\gamma$ there, including both displacements of a reflected pair. The paired Hadamard product gives
$$
 \frac{\Psi(w)}{\Psi(0)}
 =\prod_{\gamma>0}\frac{(w+|\delta|)^2+\gamma^2}{\delta^2+\gamma^2}. \tag{3}
$$
In detail, in the centered genus-one product pair $\delta+i\gamma$ with its negative. Evenness removes the remaining linear exponential. Each right-half-plane Blaschke factor, in $w$ coordinates, is a constant of modulus one times $(w-w_\rho)/(w+\bar w_\rho)$. Division reflects each right site to the left without changing its ordinate. In the original positive-ordinate pair and its negative there is one such site if $\delta\ne0$, producing the numerator in (3). Normalize each pair at $w=0$ to fix the constants. The products converge locally after pairing since $\sum_{\gamma>0}\gamma^{-2}<0.12$. This loose bound follows from [Packet §3](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/research/det2/Packet.md#L64-L84), which gives $|\gamma|>4$ and $\sum_\rho |w_\rho|^{-2}<0.11$. The expression at $w=0$ uses analytic continuation across $z=-1$. There is no zero there by the alternating series.

On a radius starting at $z=z(it)$ set $w(rz)=\sigma+it'$ and $b=(1-r)/(1+r)$. Direct substitution gives
$$
 w(rz)=\frac{it+ab}{1+ibt/a},\qquad
 \sigma=\frac{b(a^2+t^2)}{a(1+(bt/a)^2)},\qquad
 |t-t'|=\sigma v,\quad v=\frac{b|t|}{a},\quad |t'|\le|t| .
$$
Suppose first $0<\sigma\le3/2$. Then $v^2\le b\sigma/(a-b\sigma)<1$ and
$$
 v=\frac{\sigma|t|(1+v^2)}{a^2+t^2},\qquad (|t|+2)v\le 2.2\sigma. \tag{4}
$$
For the last inequality use $t^2+2|t|\le1.1(a^2+t^2)$.

We claim
$$
 |\Psi(it)|\le e^{4\sigma^2}|\Psi(\sigma+it')|. \tag{5}
$$
Set $Y=|t|+2$. For $\gamma\le 2Y$ consider the individual linear factors in (3). For $c=|\delta|$, $x=t'\pm\gamma$ and $u=t-t'$,
$$
 c^2+(x+u)^2\le (1+v^2)((c+\sigma)^2+x^2)
$$
by $|u|=\sigma v$ and Cauchy–Schwarz. Thus each quadratic factor costs at most $\log(1+v^2)\le v^2$ in the log of the ratio. Their number is bounded by $0.12(2Y)^2$, so the total is at most $0.48Y^2v^2$.

For $\gamma>2Y$ first move horizontally from $it$ to $\sigma+it$. Each linear factor increases in modulus. On the vertical segment to $\sigma+it'$ one has $|w+c|\le Y$ and
$$
 \left|\frac{2(w+c)}{(w+c)^2+\gamma^2}\right|\le 3Y/\gamma^2.
$$
The log cost for these factors is at most $0.36Y\sigma v$. By (4) the two costs sum to less than $4\sigma^2$. At any boundary zero the estimate is immediate. This proves (5) without a spacing or simplicity assumption.

On $1/2\le\Re s\le2$, $|\Im s|\le |t|$, one has
$$
 |A'(s)/A(s)|\le 9+\log(3+|t|).
$$
Indeed in $\psi(u)=-\gamma_E-1/u+\sum_{n\ge1}u/(n(n+u))$ with $u=s/2$ use $|u|\le|n+u|$, sum up to $\lceil |u|\rceil$ by the harmonic sum and bound the rest by $|u|\sum_{n>\lceil|u|\rceil}n^{-2}\le1$. The segment length along the two moves is $\sigma(1+v)\le2\sigma$. Also $|t|=O(\tau^{-1/2})$ in this case by the formula for $\sigma$. With (5) this gives for all sufficiently large $M$
$$
 \left|\frac{H(z)}{H(rz)}\right|\le \exp(10\ell\sigma)
 \qquad (|z|=1,\ \sigma\le3/2). \tag{6}
$$

## 3. Damping and the full norm

For $|z|=1$ the multiplier has modulus $\exp(Ld-Lp(z))$ with
$$
 p(z)=d\Re\frac{1+Rz}{1-Rz}
 =\frac{d^2(2-d)}{d^2+(1-d)|1-z|^2}
 \ge \frac{\tau}{\tau+|1-z|^2}.
$$
Since $\sigma=a(1-r^2)/|1-rz|^2\le4a\tau/|1-z|^2$ for $r\ge1/2$, we have
$$
 p(z)\ge\frac{\sigma}{4a+\sigma}\ge\frac{\min(1,\sigma)}{41}.
$$
By (6) the modulus of $HU_M$ on $\sigma\le3/2$ is at most $e^{Ld}$, since $1000/41>15$. On the remaining arc, $\Re s(rz)>2$, so $|G(rz)|=|B(rz)/F(rz)|\le4$ by the Euler product. Its contribution to the squared norm is at most $16 e^{2Ld-2L/41}\|F\|_2^2$. Therefore
$$
 \|HU_M\|_2^2\le e^{2Ld}\big(1+O(M^{-40})\big).
$$
The constant coefficient of $HU_M$ is one. It follows that
$$
 \|1-HU_M\|_2^2=\|HU_M\|_2^2-1\ll Ld\ll \ell^2/\sqrt M. \tag{7}
$$
In particular the accumulation point $1$ costs only the width of the damping times its logarithmic strength.

## 4. Truncation does not assume reciprocal control for the original function

We need an upper on $G=1/H$ even near possible right sites. Put $s=1/2+\sigma+it$ with $0<\sigma\le3/2$. The local disk argument of [Prediction §5](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/local/proofs/Prediction.md#L130-L149) gives
$$
 \log^+ |G(z(s-1/2))|
 \le (23+15\log(4/\sigma))\log(36(5+|t|)). \tag{8}
$$
Here is the modification that matters. By conjugation take $t\ge0$ and $j=\lfloor t\rfloor$. On the disk of radius $15/8$ about $2+i(j+1/2)$ the pole-cancelled function of $s$ is bounded by $9(j+5)$ by the fractional-part integral. At the center its modulus is at least $1/4$. Jensen counts at most $15\log(36(j+5))$ zeros in radius $7/4$. Remove these by the finite disk Blaschke product. Harnack bounds the negative log modulus of the zero-free quotient by $23\log(36(j+5))$ in radius $8/5$, containing the whole rectangle. Each removed factor is at least $|s-\rho|/4$ in modulus. For a left or line zero this is at least $\sigma/4$. For a right zero multiply the reciprocal estimate by the corresponding factor of $B$, whose modulus is $|s-\rho|/|s+\bar\rho-1|$. The resulting cost is at most $4/\sigma$. All unused factors of $B$ have modulus at most one. Continuity covers the removed sites themselves. This proves (8).

For $|z|\le e^{\tau/2}$ the point $rz$ is in radius $e^{-\tau/2}$. Its $\sigma$ is at least $a\tanh(\tau/4)\ge\tau$ eventually, and $|t|\le 50/\tau\le M$. Equations (8) and the elementary Euler-product bound on $\sigma\ge3/2$ give
$$
 \sup_{|z|\le e^{\tau/2}} |G(rz)|\le e^{100\ell^2}
$$
for all sufficiently large $M$. Also $R e^{\tau/2}<1$, so $|W_M(z)|\le e^{Ld}$ on this larger disk. Cauchy and the geometric tail now give
$$
 \|P_M-U_M\|_\infty
 \le (1+\|\chi\|_\infty)
   \frac{\exp(100\ell^2+Ld-M\tau/6)}{1-e^{-\tau/2}}
 \le e^{-1000\ell^2}
$$
eventually on the closed unit disk. Multiplication by $H\in H^2$ and (7) prove (2). Smoothness beyond the indicated plateau and boundedness of the cutoff was not needed. The dilation and the multiplier are essential to this estimate.

## 5. The common approximation and its exact obstruction

For $N=M+k$ take $P_j=z^jQ_M$ for $0\le j<k$. Each degree is at most $N-2$. Dropping the truncation in the sum of the $k$ squared residuals gives the asserted common bound by (2). If $D=0$ the construction works for large $k$ already at $M=\lceil C k^2\log^4(2+k)\rceil$ for a sufficiently large absolute $C$ and a fixed cutoff. In that case $G=1/F$ and the construction takes a radial and angular regularization of the formal reciprocal coefficients. It differs from applying $\chi(j/M)$ alone to those coefficients.

For general $D$, the optimum full-norm squared error for degree below $M$ is $d_M=1-e^{-2A_M}$ by [Prediction §1](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/local/proofs/Prediction.md#L46-L57). Apply the orthogonality identity of (2) to $Q=\beta P$ for arbitrary $P$ of degree below $M$. As $\beta>0$, minimizing gives
$$
 d_M=1-\beta^2+\beta^2 d_M^H,\qquad
 d_M^H=\min_{\deg P<M}\|1-HP\|_2^2=1-e^{-2(A_M-D)} .
$$
Equation (2) thus proves $0\le 1-e^{-2(A_M-D)}\ll\ell^2/\sqrt M$ and the claimed upper bound for $A_M-D$.

For this **particular** construction the full-norm obstruction also appears in the truncated test. At fixed $k$, $1-FQ_M\to1-\beta B$ in $H^2$, and each projection onto the first $N-j$ coefficients tends strongly to the identity. Thus the sum of the $k$ projected squared errors tends to $k(1-\beta^2)$. The next result analyzes the minimum over arbitrary common polynomials, even when their full norms are unbounded.

## 6. The optimal common error over all section sizes

Write $E_M$ for polynomials of degree below $M$ and put
$$
 J_{k,M}=\min_{Q\in E_M}\sum_{\ell=0}^{M+k-1}
    \min(k,M+k-\ell)\,|[z^\ell](1-FQ)|^2 .
$$
For fixed $M$, $J_{k,M}/k$ is nondecreasing in $k$. Indeed the normalized weights are one up to $\ell=M$ and $(1-(\ell-M)/k)_+$ thereafter. The following limits hold.

* If the first $k$ interior zeros $\lambda_j$ in order of increasing modulus include all those of modulus $|\lambda_k|$, set $\alpha_j=-\log|\lambda_j|$. For some $c>0$ depending on this selection,
  $$
  \frac{J_{k,M}}k
  =1-\exp\left(-2\sum_{j=1}^k\alpha_j\right)+O_{F,k}(e^{-cM}). \tag{9}
  $$
  All multiplicities are included. No bound on a minimum separation is assumed. The hypothesis covers a last interior zero followed only by boundary zeros.
* With no restrictions on ties, multiplicities or the total number of interior zeros,
  $$
  \boxed{\quad\lim_{k\to\infty}\ \inf_{M\ge1}\frac{J_{k,M}}k
          =1-e^{-2D}.\quad} \tag{10}
  $$
  The limit is increasing in the weak sense. In particular any positive $D$ forces linear growth of the best common total, even if the full product norms are allowed to diverge. This conclusion is about a common $Q$. Separate polynomials for each target lead to the different criterion $\mathcal E_{k,N}$ in Blocks.

### Proof of (9)

Set $N=M+k$, let $V$ be the diagonal matrix of the normalized weights in the first $N$ coordinates and let $\Pi_N$ truncate to those coordinates. In the unweighted space $E_N$ the range $Y=\Pi_N(FE_M)$ has codimension $k$ by triangularity. It is the common kernel of the $k$ coefficient functionals
$$
 h\longmapsto [z^{N-1}]\frac{p(z)h(z)}{F(z)},\qquad p\in E_k .
$$
Indeed they vanish on $Y$ since $\deg(pQ)\le N-2$. Taking monomials $p$ gives independent rows by the nonzero constant coefficient of the formal reciprocal. With $e_0=1$, the normalized objective is the squared projection of $e_0$ on $V^{-1/2}Y^\perp$, since $V^{1/2}e_0=e_0$.

Let $\Lambda$ denote the selected distinct zeros and $b_\lambda$ their orders. Choose a radius $R_0<1$ larger than their moduli with no other zeros on or inside it. For each $\lambda\in\Lambda$ and $1\le b\le b_\lambda$, choose $p_{\lambda,b}\in E_k$ by polynomial Hermite interpolation to agree with the analytic function
$$
 F(z)(1-z/\lambda)^{-b}
$$
at each $\nu\in\Lambda$ through order $b_\nu-1$. Existence and uniqueness follow from the coprime ideals $(z-\nu)^{b_\nu}$ of total degree $k$. Then
$$
 [z^n]\frac{p_{\lambda,b}}{F}
   =\binom{n+b-1}{b-1}\lambda^{-n}+O(R_0^{-n})
$$
by removing the prescribed principal part and applying Cauchy's estimate.

Put $n=N-1-\ell$. Multiply this row of the coefficient functionals by $\lambda^{N-1}$. Its $\ell$th entry becomes
$$
 \binom{N-1-\ell+b-1}{b-1}\lambda^\ell
 +O\left((|\lambda|/R_0)^{N-1} R_0^\ell\right).
$$
For $1\le b\le b_\lambda$ the polynomials in $\ell$ here have successive degrees $b-1$, fixed nonzero leading coefficients and lower coefficients polynomial in $N$. The triangular inverse therefore also has entries polynomial in $N$. Taking these row combinations gives the rows $\ell^j\lambda^\ell$, $0\le j<b_\lambda$, with error $O(e^{-cM})$ in coefficient norm for some $c>0$. This includes the tail past $N$ on padding the finite rows by zero. Conjugate the coefficients to obtain the representing vectors. Multiplication by $V^{-1/2}$ leaves the same limits and exponential accuracy because its norm is at most $\sqrt k$ and it is the identity through index $M$.

The limiting vectors are independent by Hermite interpolation, since $(z\,d/dz)^j$ through order $b_\lambda-1$ gives the same evaluation data as ordinary derivatives there and $\lambda\ne0$. Their Gram matrix is invertible. The projection formula with its inverse thus gives exponential convergence of the projections. The limiting orthogonal complement consists exactly of the multiples in $H^2$ of the finite Blaschke product $B_\Lambda$ with the selected zeros. Indeed successive divisions at those zeros preserve the boundary norm. The squared projection of $1$ on the jet space equals $1-|B_\Lambda(0)|^2$, proving (9).

### Proof of (10)

For every $k$, $J_{k,M}/k\le d_M$ by dropping the truncations. Taking the infimum and using §5 gives the desired upper. For the reverse, first note that for fixed $M$,
$$
 \lim_{k\to\infty}J_{k,M}/k=d_M .
$$
All entries of the weighted least-squares Gram matrix, including the target, converge by dominated convergence to those for the full $H^2$ norm. The Gram on $F E_M$ is strictly positive by triangularity, so the minima converge by the finite projection formula.

Now fix any finite selection of the first $m$ interior zeros ending at a gap as in (9). For all $k\ge m$,
$$
 J_{k,M}/k\ \ge\ J_{m,M}/m\
 \ge 1-\exp\left(-2\sum_{j=1}^m\alpha_j\right)-O_{F,m}(e^{-c_mM}).
$$
For any chosen tolerance this gives the lower at all sufficiently large $M$, uniformly for every $k\ge m$. The remaining finitely many $M$ satisfy the same lower eventually in $k$ by the fixed-$M$ limit and $d_M\ge1-e^{-2D}$. Exhaust the interior zeros by selections ending at gaps. If there are finitely many use the full list, and for the empty list nonnegativity suffices. This proves (10).

## 7. A matching power of the degree and a lower bound on the common size

The accumulation of boundary zeros forces a cost even after dividing out every interior zero. Unconditionally,
$$
 \sqrt{\frac{\log M}{M}}\ \ll\ d_M^H=1-e^{-2(A_M-D)}\ \ll\ \frac{\log^2 M}{\sqrt M}. \tag{11}
$$
Since $d_M^H\to0$, we have $A_M-D\sim d_M^H/2$ and obtain the two-sided bound stated at the start. In particular $A_M-D=M^{-1/2+o(1)}$. For the original residual, §5 gives the unconditional dichotomy
$$
 \lim_{M\to\infty}\frac{\log d_M}{\log M}
 =\begin{cases}-1/2& D=0,\\0& D>0.\end{cases} \tag{12}
$$
In the second case the error tends to the strictly positive constant $1-\beta^2$. The full-norm error is positive at every finite degree, since an exact polynomial inverse of $F$ would make zeta rational.

The argument below proves a lower bound even with truncation. Define $J_{k,M}^H$ by the formula for $J_{k,M}$ in §6 with $F$ replaced by $H$. Put $h=\min(k,M)$ and let $M$ tend to infinity with $h/\ell^2\to\infty$, where $\ell=\log M$. Set
$$
 b=\min(\ell,\sqrt h/\ell),\qquad T=10^{-4}\frac{\sqrt{bh}}{\ell}.
$$
We prove
$$
 \frac{J_{k,M}^H}k\ \gg\ \frac{T\log T}{M}
 \ \gg\ \frac{\sqrt{h/\ell}\log h}{M}\quad\text{if }h\ge\ell^4. \tag{13}
$$
The first inequality holds throughout the stated limit. The second uses $b=\ell$ and $\log T\gg\log h$ in the indicated subrange. Taking $k=M$ and using $J_{M,M}^H/M\le d_M^H$ gives the lower in (11). The upper is (2).

### A bound on the trial polynomial

Take a minimizing $Q$ in $J_{k,M}^H$. The normalized objective is at most one by the zero polynomial. Its first $M$ weights equal one, so $\|\Pi_M(HQ)\|_2\le2$. Use $G=1/H$ from §1. On $|z|=e^{-1/M}$, (8) and the elementary Euler-product bound give $|G|\le\exp(100\ell^2)$ for large $M$, since $\sigma\ge1/M$ and $|t|\le50M$. By Cauchy's estimate for $G$ on that circle each of its first $M$ coefficients is at most $\exp(1+100\ell^2)$ in modulus. The exact triangular identity $Q=\Pi_M(G\Pi_M(HQ))$ gives
$$
 \|Q\|_\infty\le\exp(110\ell^2). \tag{14}
$$
Here the norm is the supremum on the unit circle. This weak bound allows the unseen product tail to be very large.

### Many short arcs and a reproducing kernel

Put $\epsilon=b/(100T^2)$ and $p=\lceil 200\ell^2\rceil$. Then $b\to\infty$ and $b/T=10^4\sqrt b\,\ell/\sqrt h\le10^4/\sqrt b\to0$. Write $N(X)$ for the count of nontrivial zeros with $0<\gamma<X$ and $N_0(X)$ for the count on the line, both with multiplicity. By [Bui, Conrey and Young, Theorem 1.1](https://arxiv.org/pdf/1002.4127#page=1), $N_0(X)\ge0.4N(X)$ for all sufficiently large $X$. By [Hasanalizade, Shen and Wong, Table 1](https://arxiv.org/pdf/2107.06506#page=1), $N(X)\sim X\log X/(2\pi)$, where the endpoint convention is immaterial by taking one-sided limits. It follows that
$$
 N_0(2T)-N_0(T/2)\ \ge\ 0.4N(2T)-N(T/2)\ \gg\ T\log T .
$$
To get enough separated points we use a short-interval second moment. Put $v=2\pi/\log T$. By [Maples and Rodgers, Corollary 4.1](https://arxiv.org/pdf/1404.3080#page=8), with moment two, shift index zero and a fixed nonnegative weight bounded away from zero on $[1/4,3]$ such as $\big(\sin(x/2)/(x/2)\big)^2$,
$$
 \int_{T/4}^{3T}|N(t+v)-N(t)|^2\,dt\ll T.
$$
This unconditional estimate follows there from Fujii's theorem. For $X(t)$ counting the line zeros in $[T/2,2T)$ also lying in $[t,t+v)$, we have $\int_{T/4}^{3T} X(t)\,dt\gg vT\log T\gg T$. Thus $X(t)>0$ on a set of measure $\gg T$ by Cauchy–Schwarz. Select a maximal set of line ordinates in $[T/2,2T)$ separated by at least $v$. Each $t$ with $X(t)>0$ lies within $2v$ of some selected ordinate. Hence the number selected is $\gg T\log T$.

For each selected $\gamma$ let $\eta=z(i\gamma)$. For distinct selected ordinates and all large $T$,
$$
 |z(i\gamma)-z(i\gamma')|
 =\frac{20|\gamma-\gamma'|}{|10+i\gamma|\,|10+i\gamma'|}
 \ge\frac{4v}{T^2}>\frac{2}{M}
$$
since $T^2\log T\le 10^{-8}h$. The angular arcs of radius $1/M$ are disjoint. The larger arcs of radius $\epsilon$ used for polynomial approximation may overlap.

In the complex disk $|z-\eta|\le8\epsilon$ one has $|s(z)-s(\eta)|\le b/20$. Indeed $|1-\eta|\ge8/T$ and $|1-z|\ge4/T$, and the numerator of the difference after clearing these denominators is $20|z-\eta|$. Throughout the disk $T/4\le\Im s\le3T$, so $F$ is analytic there. Since $B$ extends across the unit circle away from $1$ with modulus one there, $H$ continues to the given disk by
$$
 H(z)=F(z)\overline{B(1/\bar z)}\qquad (|z|>1).
$$
The analytic expressions agree across the common arc by reflection. Thus $H(\eta)=0$ and $|H|\le |F|$ on the exterior part.

For that exterior part we give the needed growth estimate. By $\xi(s)=\xi(1-s)$,
$$
 |F(z)|=\left|\frac{A(s)}{A(1-s)}\right|
   \left|\frac{-s}{1-s}\zeta(1-s)\right|.
$$
The second factor is $O(T)$ by the [fractional-part formula of Prediction](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/local/proofs/Prediction.md#L59-L83), since $\Re(1-s)\ge1/2$. For the ratio use $|A(1-s)|=|A(1-\bar s)|$ and integrate horizontally over length at most $b/10$. Throughout this segment $|A'/A|\le 10+\log(4T)$ for large $T$. To see this, in the digamma term at $s'/2$ shift the argument to real part at least $1/4$ by $O(1+b)$ nonnegative integer steps. The recurrence costs $O((1+b)/T)=o(1)$ and the series estimate in §2 applies at the shifted argument of modulus $\le2T$. This bounds $|H|$ by $e^{\ell^2}$ on the exterior part for all sufficiently large $M$.

For the interior part use planar area $dA$ and the Hardy bound
$$
 \int_{1-8\epsilon\le|z|<1}|H(z)|^2\,dA(z)\le16\pi\epsilon\|H\|_2^2.
$$
Applying the disk mean inequality for $|H|^2$ on disks of radius $4\epsilon$ centered at each $|z-\eta|\le4\epsilon$ gives $|H(z)|\ll\epsilon^{-1/2}+e^{\ell^2}\ll e^{\ell^2}$ there. The degree $p$ Taylor approximation $U_\eta$ of $H$ at $\eta$ satisfies $U_\eta(\eta)=0$ and, for $|u|\le\pi$,
$$
 \begin{aligned}
 |H(\eta e^{iu})-U_\eta(\eta e^{iu})|&\ll e^{\ell^2}4^{-p}
                 &&(|u|\le\epsilon),\\
 |U_\eta(\eta e^{iu})|&\ll e^{\ell^2}(p+1)(|u|/\epsilon)^p
                 &&(|u|\ge\epsilon).
 \end{aligned} \tag{15}
$$
Both assertions are Cauchy estimates on that disk with $|\eta e^{iu}-\eta|\le|u|$.

Set $q=\lceil4\pi/\epsilon\rceil$, $n=M+\lfloor h/4\rfloor$ and define
$$
 K(u)=\left(\sum_{j=-n}^n e^{iju}\right)
       \left|\frac1q\sum_{j=0}^{q-1}e^{iju}\right|^{2p}.
$$
The second factor has Fourier support in $[-p(q-1),p(q-1)]$, with $p(q-1)\le h/8$ eventually since $\epsilon=10^6\ell^2/h$ and $4\pi(201)<10^6/8$. Its Fourier coefficients are nonnegative by convolution and sum to one by its value at zero. Thus $0\le\widehat K(j)\le1$ and the Fourier coefficients of $K$ equal one on $|j|\le n-p(q-1)$, including $|j|\le M+p$ eventually. Its support is within $|j|\le M+h/2$. Also
$$
 \|K\|_2^2\le2n+1,\qquad
 |K(u)|\le(2n+1)\left(\frac{\epsilon}{4|u|}\right)^{2p}
 \quad(0<|u|\le\pi). \tag{16}
$$
These follow by the bound one on the second factor and the geometric sum estimate.

### Forcing error in visible coefficients

Write $E=1-HQ$ and use normalized angular measure. Reproduction gives
$$
 \int K(u)\big(1-U_\eta(\eta e^{iu}) Q(\eta e^{iu})\big)\,dm(u)=1.
$$
On the short arc we may replace $U_\eta$ by $H$ with error $o(1)$ by (14)–(16), since $4^{-p}\exp(111\ell^2)$ beats any fixed inverse power of $M$. The contribution from outside the short arc is $o(1)$ for either polynomial product $U_\eta Q$ or analytic product $HQ$. For the first use the second line of (15) with (16). For the second use $\|H\|_2\|Q\|_\infty$ and the supremum bound on $K$ outside. All estimates are uniform in the selected ordinates. It follows that
$$
 \left|\int K(u)E(\eta e^{iu})\,dm(u)\right|\ge1/2.
$$
Define
$$
 Y(z)=\sum_{j=0}^{M+\lfloor h/2\rfloor}\widehat K(-j)\big([z^j]E\big)z^j .
$$
Here $[z^j]E$ is a scalar. The integral is $Y(\eta)$ by Fourier support. The normalized weights on these retained coefficients are at least $1/2$, so $\|Y\|_2^2\le 2J_{k,M}^H/k$.

For completeness, write $g(t)=|Y(e^{it})|^2$. At each selected $\eta$, its value is at most its average over the arc of radius $1/M$ plus the integral of $|g'|$ over that arc. The arcs are disjoint. By Cauchy–Schwarz and Parseval,
$$
 \sum_\eta |Y(\eta)|^2
 \le \pi M\|Y\|_2^2+\int_0^{2\pi}|g'(t)|\,dt
 \le\big(\pi M+4\pi(M+h/2)\big)\|Y\|_2^2.
$$
Each term on the left is at least $1/4$. The number of terms is $\gg T\log T$. This proves (13).

In particular for all sufficiently large $k$, success of a common polynomial in the sense $J_{k,M}\le1/2$ requires
$$
 M\gg k^{3/2}\sqrt{\log k} . \tag{17}
$$
Indeed, there are no such pairs eventually when $D>0$ by (10). Otherwise $H=F$ and $J_{k,M}^H=J_{k,M}$. Consider a sequence with unbounded $k$, restricting to $M\le k^2$ since larger sizes already satisfy (17). Then $M\to\infty$ by the fixed-$M$ limit and $d_M>0$. Thus $h\ge\ell^4$ eventually. If $M\le k$, the second estimate of (13) would give $1\gg k\sqrt{\log M/M}$, impossible. In the remaining case $h=k$ and $\log M\le 2\log k$, proving (17). This is a restriction on the common-polynomial construction only.

## 8. Scope

Multiplying $H$ by a nonconstant interior Blaschke product leaves every boundary modulus used by the construction unchanged. What changes is the center value and hence $\beta$. The ordinary boundary approximation has been controlled without assuming RH, but attaining $\beta=1$ for the actual center value $f_0=(19/21)\zeta(21/2)$ is still exactly the missing equality. No conclusion of the arithmetic preprints is used.
