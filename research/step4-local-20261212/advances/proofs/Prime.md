# What averaging over the auxiliary prime can establish

**S1-N2 and S2 · independent paper argument · 12 December 2026**

On the complete window $[D^{2/3},D]$, the weighted ramps for almost all allowed primes $d$ between $D$ and $2D$ follow the same untwisted progression ramp, up to an error near the square-root scale. The mean positive energy has an exact growth exponent on each subfamily of size $D^{1-o(1)}$. A second result concerns the finite sums over inert primes in [S12](../study/continuation/S12.md). The proofs use classical sieve and prime distribution theorems. They use no height comparison, fitted arithmetic family, fixed-modulus upper from the project or RH assumption.

The remaining unknowns for the literal selected-prime targets separate exactly into a statement about the fixed untwisted family and a statement about the best **all-height** strip among the twists. Sections 5 and 6 give the quantifiers. The growing-conductor estimates below do not prove either unknown.

## 1. Objects and inputs

Let $M=18480$, $A=1/3840$, $a_n=\mathbf1_{n\equiv1\pmod M}\Lambda(n)$. An allowed $d$ is a prime congruent to $9239\pmod M$, and $\chi_d(n)=(n/d)$. Write $\mathcal D(D)$ for the allowed primes in $[D,2D]$, $D\ge3$. We use $*$ for the **untwisted progression**, which is distinct from the unrestricted zeta ramp. Take
$$
 a_{*,n}=a_n,\qquad a_{d,n}=a_n(1-\chi_d(n)),\qquad
 F_i(s)=\sum_{n\ge1}a_{i,n}n^{-s}=\frac A{s-1}+C_i+A+O_i(s-1)
$$
where the series starts in $\Re s>1$ and the expansion is at one. Character orthogonality gives the pole and the constants. In particular $C_d$ is the constant in [S12 §2](../study/continuation/S12.md), including the subtraction of $A$ from the Laurent constant. Define
$$
 R_i(x)=\sum_{n\le x}a_{i,n}(1/n-1/x)-A\log x-C_i,\qquad
 E_i(Y)=\int_Y^{Y^{3/2}}[R_i(x)]_+^2\,dx .
$$
This is the project's positive energy since $G_i(x)=xR_i(x)$.

The two sieve estimates used below are (1) and (2) on p. 1 of [Zihao Liu, *Explicit quadratic large sieve inequality*](https://arxiv.org/pdf/2505.09637#page=1), the classical primitive-character large sieve and Heath-Brown's quadratic large sieve. For coefficients $c_n$ supported in $(N,2N]$ the relevant upper bounds on $\sum_{d\in\mathcal D(D)}|\sum c_n\chi_d(n)|^2$ are
$$
 (4D^2+2N)\sum |c_n|^2,\qquad
 C_\eta(DN)^\eta(D+N)\sum_{mn=\square}|c_m c_n|\quad(\eta>0). \tag{1}
$$
Indeed the $\chi_d$ are distinct primitive quadratic characters of conductor at most $2D$. The last sum involves **ordered** pairs. We use Siegel–Walfisz as stated in [Alex Rice, *Sárközy's theorem for P-intersective polynomials*, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83828#page=6) for the far tail. The prime-only version there implies the von Mangoldt version by adding $O(\sqrt N\log^2(2N))$ per residue class. Constants need not be effective. No uniformity in a growing $M$ is claimed.

## 2. A maximal family bound on all real cutoffs

**Theorem 1.** For every fixed $B\ge0$ and $\varepsilon>0$,
$$
 \boxed{\quad
 \sum_{d\in\mathcal D(D)}
 \sup_{x\ge2}\,\min(x,D)\log^{2B}(2x)\,|R_d(x)-R_*(x)|^2
 \ll_{B,\varepsilon,M} D^{1+\varepsilon}.\quad} \tag{2}
$$
The supremum is taken separately for each $d$. Both the cutoff and a later window may depend on $d$.

**Centering.** For each fixed $d$, the prime number theorem in progressions modulo $Md$ and the Chinese remainder theorem give
$\sum_{n\le u}a_n\chi_d(n)\ll_d u e^{-c_d\sqrt{\log u}}$ for large $u$. The main terms cancel because $\sum_{r=1}^{d-1}\chi_d(r)=0$. Partial summation gives convergence at one and continuity there from the right, so $C_*-C_d=\sum a_n\chi_d(n)/n$. Thus, with the original order of summation,
$$
 T_d(x):=R_d(x)-R_*(x)
 =\frac1x\sum_{n\le x} a_n\chi_d(n)+\sum_{n>x}\frac{a_n\chi_d(n)}n
 =\sum_{n\ge1}\frac{a_n\chi_d(n)}{\max(n,x)} . \tag{3}
$$
Keeping this constant matters even when $x$ is much smaller than $d$.

**Maximal blocks.** For dyadic $N\ge1$ put
$$
 L_N=\log(2N),\qquad
 H_{d,N}=\max_{N\le t\le2N}\Big|\sum_{N<n\le t}a_n\chi_d(n)\Big|.
$$
Each prefix decomposes into at most $1+\log_2N$ aligned binary intervals, at most one per length. Cauchy–Schwarz bounds the square of the maximum by $1+\log_2N$ times the sum of the squares over all tree nodes. Apply (1) to each node with ambient endpoint $2N$. At each level the squared coefficient sums add, and the within-node square-product sums are at most the full nonnegative square-product sum. The latter is $O(N L_N^3)$ since $|a_n|\le L_N$ and the number of ordered pairs $mn=\square$ is at most
$\sum_{q\le2N}\lfloor\sqrt{2N/q}\rfloor^2\ll NL_N$
by writing $m=qv^2,n=qw^2$ with the same squarefree part. Hence
$$
 \sum_d H_{d,N}^2\ll_\eta
 N L_N^5\min\{(DN)^\eta(D+N),\ D^2+N\}. \tag{4}
$$
This bound includes all prime powers.

Abel summation with the decreasing weight in (3) bounds the block by $H_{d,N}/\max(x,N)$. For every $x\ge2$,
$$
 \frac{\sqrt{\min(x,D)}\log^B(2x)}{\max(x,N)}
 \le C_B\frac{\sqrt{\min(N,D)} L_N^B}{N}.
$$
For $x\le N$ this is monotonicity. For $x>N$ the extra ratio is at most $(x/N)^{-1/2}(1+\log(x/N)/\log 2)^B$, which is bounded. Consequently the square root of the left side of (2) is at most
$$
 C_B\sum_{N\ \mathrm{dyadic}}
 \frac{\sqrt{\min(N,D)} L_N^B}{N}
 \Big(\sum_d H_{d,N}^2\Big)^{1/2}. \tag{5}
$$
The triangle inequality first applies to finite sums. The following convergent bounds justify passage to the limit.

**Three ranges.** For $N\le D^2$, the quadratic bound in (4) makes each summand in (5) at most
$C_\eta D^{1/2+3\eta/2}L_N^{B+5/2}$,
using $\min(N,D)(D+N)/N\le2D$. For $D^2<N\le\exp(D^\lambda)$ the classical bound gives $O(\sqrt D L_N^{B+5/2})$ per summand, for a total $O_B(D^{1/2+\lambda(B+7/2)})$. Here $\lambda>0$ is fixed, however small. If the middle range is empty it contributes zero.

For $N>\exp(D^\lambda)$ and $D$ sufficiently large, $Md\le2MD\le(\log N)^{2/\lambda}$. Siegel–Walfisz on the $d-1$ reduced classes specified by $n\equiv1\pmod M$ and $n\equiv r\pmod d$ gives
$$
 H_{d,N}\ll_{\lambda,M} DN\exp(-c_\lambda\sqrt{\log N}).
$$
The main terms cancel on each prefix. The remaining sum in (5) is at most a constant times $D^2\sum_{j\gg D^\lambda} (1+j)^B e^{-c'\sqrt j}$, smaller than every inverse power of $D$. Now choose $3\eta/2<\varepsilon/4$ and $\lambda(B+7/2)<\varepsilon/4$, absorb the logarithms in the first range and square (5). This proves (2). For $1\le x\le2$ the difference in (3) is constant because $a_1=a_2=0$, so (2) extends to $x\ge1$.

**Consequence.** For each $\tau>0$, all but $O_{B,\tau}(D^{1-\tau})$ allowed primes in the block satisfy, simultaneously for every $x\ge2$,
$$
 |R_d(x)-R_*(x)|\le
 \frac{D^\tau}{\sqrt{\min(x,D)}\log^B(2x)} . \tag{6}
$$
This is Markov's inequality with $\varepsilon=\tau$. For $0<\delta\le1$ and $s>0$ choose $\tau=\delta s$ and $B=0$. On $D^\delta\le x\le D$ the right side is at most $x^{-1/2+s}$. Any fixed finite list of avoidance rectangles may be imposed as well by discarding a further power-saving exceptional set, by [BadDensity.lean](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Weighted/S1/BadDensity.lean). Neither the base term $R_*$ nor the factor $\min(x,D)$ can be dropped from this proof.

## 3. Exact positive energy on growing conductor blocks

Write $\Theta_*$ for the supremum of the real parts of nontrivial zeros of the Dirichlet $L$-functions of all characters modulo $M$, and $a_*=\Theta_*-1/2$. We have $0\le a_*\le1/2$ by reflection and the zero strip. All estimates here include the endpoints. Write $\operatorname{av}_S$ for the arithmetic mean over a nonempty finite set $S$.

**Theorem 2.** Set $D=Y^{3/2}$. For every sequence of subsets $S_Y\subseteq\mathcal D(D)$ satisfying $\log |S_Y|/\log D\to1$,
$$
 \boxed{\lim_{Y\to\infty}
 \frac{\log(1+\operatorname{av}_{S_Y} E_d(Y))}{\log Y}=3a_*.} \tag{7}
$$
This holds along arbitrary divergent real horizons on which the subsets are defined. For every fixed accuracy $\nu>0$, all but $O_\nu(D^{1-c_\nu})$ primes in $\mathcal D(D)$ have $|\log(1+E_d(Y))/\log Y-3a_*|<\nu$ for some $c_\nu>0$, once $Y$ is large. The full block is eligible by the fixed-modulus prime number theorem, as is its intersection with finitely many fixed avoidance conditions.

**The baseline.** The transform and its initial domain are
$$
 H_i(s)=\int_1^\infty R_i(x)x^{-s}\,dx
   =\frac{F_i(s)}{s(s-1)}-\frac A{(s-1)^2}-\frac{C_i}{s-1},\qquad \Re s>1 . \tag{8}
$$
This follows by integrating the ramp term by term. For the untwisted family $F_*=-A\sum_{\xi\bmod M} L'/L(s,\xi)$. Every nontrivial zero $\rho$ yields a simple pole of $H_*$ with residue $A U(\rho)/[\rho(1-\rho)]$, where $U$ is total multiplicity. There is no cancellation and all real residues in the open strip are positive. The point 1 is removable by (8).

For completeness, whenever $\Theta_*<\theta<1$,
$$
 |R_*(x)|\ll_{M,\theta} x^{\theta-1}\qquad (x\ge2). \tag{9}
$$
Invert $F_*(s)x^{s-1}/[s(s-1)]$ on $\Re s=2$. Absolute convergence allows inversion termwise, with scalar inverse $(1/n-1/x)_+$, including zero at $x=n$. Move to $\Re s=\theta$ and remove the residue $A\log x+C_*$ at one. To justify the shift, center disks at $2+it$, $|t|\ge4$, of radius $2-(\Theta_*+\theta)/2$. Each $L$ has a holomorphic logarithm there, bounded at the center by its Euler series. The real part is $O_{M,\theta}(\log(2+|t|))$ from above by polynomial growth, obtained by partial summation of bounded character sums for nonprincipal characters and of $\lfloor x\rfloor-x$ after extracting the pole for the principal one. Borel–Carathéodory on a strictly smaller disk and Cauchy's derivative estimate on radius $2-\theta$ give the same logarithmic bound for $L'/L$ on $\theta\le\Re s\le2$. Thus the horizontal integrals vanish and the new vertical integral is absolutely convergent. The same proof applies to $R_d$ for fixed $d$ if both untwisted and twisted families have their nontrivial zeros strictly to the left of some line $\sigma<\theta$. The implicit constant can then depend on $d$.

It follows that $\limsup\log(1+E_*(Y))/\log Y\le3a_*$ by integration and $\theta\downarrow\Theta_*$. If $\Theta_*=1$ use $R_*(x)\ll\log^2(2x)$ directly instead. For the reverse bound the precise analytic input is the localized Landau theorem of the supplied *Companion*, Proposition 7.1.30, pp. 575–576. We give its application to track the exponent. If $0<h<3a_*$, choose an actual zero $\rho$ and $1<c<3/2$ so that $h<c(2\Re\rho-1)$. Fix $1/2<\theta<\Re\rho$ with $h<c(2\theta-1)$. On a window with $E_*(Y)\le Y^h$,
$$
 \int_{Y^c}^{Y^{3/2}} [R_*(x)]_+x^{-\theta}\,dx
 \le(2\theta-1)^{-1/2}Y^{(h-c(2\theta-1))/2}.
$$
If such windows are cofinal, $g(u)=e^uR_*(e^u)$ has positive-part majorant of weighted integral at most 1 on arbitrarily late logarithmic windows $[c\log Y,(3/2)\log Y]$. Its Laplace transform is $H_*$, it grows at most as $O(e^{2u})$ for $u\ge0$, and the pole hypotheses were verified above. Landau would give $\Re\rho\le\theta$, a contradiction. Thus $E_*(Y)>Y^h$ eventually for every such $h$, proving
$$
 \lim_{Y\to\infty}\frac{\log(1+E_*(Y))}{\log Y}=3a_* . \tag{10}
$$
For $a_*=0$ the lower bound is automatic. This argument needs no rightmost zero.

**Transfer.** Define $U_d=\sup_{x\ge1}\sqrt{\min(x,D)}\,|T_d(x)|$. Positive part is 1-Lipschitz. By the reverse triangle inequality in $L^2$,
$$
 |\sqrt{E_d(Y)}-\sqrt{E_*(Y)}|
 \le U_d\left(\tfrac12\log Y\right)^{1/2}.
$$
Taking the normalized $\ell^2$ norm over $S_Y$ and applying (2) gives
$$
 \left|\sqrt{\operatorname{av}_{S_Y}E_d(Y)}-\sqrt{E_*(Y)}\right|
 \ll_\varepsilon (D^{1+\varepsilon}\log Y/|S_Y|)^{1/2}
 \le Y^{o(1)}
$$
in the sense of an upper bound by every fixed positive power eventually. If $a_*>0$ this is $o(\sqrt{E_*})$, so the mean is even asymptotic to $E_*$. If $a_*=0$ it gives a subpower upper. This proves (7). For the individual assertion use (6) with $B=0$. Choose $\tau>0$ with $3\tau<\nu/2$ and, when $a_*>0$, also $\tau<a_*/2$. The same comparison proves the assertion outside $O(D^{1-\tau})$ primes. In particular a subpower upper on the mean over any such large subsets along a single unbounded sequence is equivalent to GRH for the untwisted family.

## 4. A uniform estimate for the actual finite inert-prime sums

For integers $k\ge2$ and real $v$ put $I_k=[k/8,4k]$ and
$$
 D_{i,k}(v)=\frac A{(1+iv)^{k+1}}
 -\frac1{k!}\sum_{\substack{p\ \mathrm{prime}\\\log p\in I_k}}
   a_{i,p}\frac{(\log p)^k}{p^{2+iv}},\qquad
 B_{i,k}=\max_{|j|\le k^2,\ j\in\mathbb Z}\frac{|D_{i,k}(j/k)|}{1+(j/k)^2}.
$$
For $i=d$ these agree exactly with [S12 §1](../study/continuation/S12.md). The allowed prime $d$ itself is absent from the progression. Write $Q=3/2$.

**Theorem 3.** Simultaneously over all orders and frequencies,
$$
 \sum_{d\in\mathcal D(D)}
 \sup_{\substack{k\ge2\\v\in\mathbb R}}
 \min\{Q^{2k},D\}\,
 \frac{|D_{d,k}(v)-D_{*,k}(v)|^2}{(1+v^2)^2}
 \ll_\varepsilon D^{1+\varepsilon}. \tag{11}
$$
At $D=Q^{2k}$ and for every $S_k\subseteq\mathcal D(D)$ with $\log|S_k|/\log D\to1$,
$$
 \lim_{k\to\infty}
 \left(1+Q^{2k}\operatorname{av}_{S_k} B_{d,k}^2\right)^{1/(2k)}
 =\frac{Q}{2-\Theta_*}. \tag{12}
$$

**Proof of (11).** At $s=2+iv$, write $[z^j]$ for Taylor coefficients at zero. From (8),
$$
 |[z^j](H_d-H_*)(s-z)|
 \le U_d\int_1^\infty \frac{(\log x)^j x^{-2}}{j!}
 (x^{-1/2}+D^{-1/2})\,dx
 =U_d(Q^{-j-1}+D^{-1/2}).
$$
For $k\ge2$ multiplication by $(s-z)(s-1-z)$ eliminates the centering difference from the coefficient identity (its contribution is linear). It costs at most a fixed multiple of $1+v^2$ and two shifts of the index. The resulting coefficient is the difference of the full Dirichlet sums.

Deleting prime powers of exponent $\ge2$ costs $O(Q^{-k})$ uniformly in $d,v$. Indeed $\sum_{p^j\le u,\ j\ge2}\log p\ll\sqrt u$ by Chebyshev's bound for squares and $O(u^{1/3}\log^2(2u))$ for higher powers. Integrate by parts against the **absolute** weight $(\log u)^ku^{-2}/k!$. The two derivative terms give $O(2Q^{-k-1}+Q^{-k})$. Deleting primes outside $I_k$ costs $O((5/8)^k)$, using the elementary estimate in S12 §3. Explicitly, on $j\le\log p<j+1$ the cost is at most $2e(j+1)^{k+1}e^{-j}/k!$. The lower tail is eventually increasing toward $k/8$ and the upper tail from $\lfloor4k\rfloor$ decreases geometrically. Their $k$th-root upper limits are at most $e^{7/8}/8$ and $4e^{-3}$, respectively. Hence
$$
 \frac{|D_{d,k}(v)-D_{*,k}(v)|}{1+v^2}
 \ll (1+U_d)(Q^{-k}+D^{-1/2}). \tag{13}
$$
Multiply by $\min(Q^k,\sqrt D)$, take the supremum, square and sum using (2).

**Proof of (12).** First the deterministic baseline satisfies
$$
 \lim_{k\to\infty}(1+Q^{2k} B_{*,k}^2)^{1/(2k)}
 = Q/(2-\Theta_*).
$$
For the upper bound use (9) in the coefficient integral for $H_*(s-z)$ to get $O_\theta((2-\theta)^{-j-1})$. In recovering the discrepancy, the exact identity
$A/(w-1)-F_*(w)=-w(w-1)H_*(w)-A-C_*w$
removes the pole at one. The preceding prime-power and truncation bounds apply. Let $\theta\downarrow\Theta_*$. If $\Theta_*=1$, use $O(\log^2(2x))$ for $R_*$, which costs only a polynomial in $j$. For $\Theta_*=1/2$ the additive 1 supplies the lower bound.

Otherwise take an actual right zero with real part $\sigma>1/2$ and any $2-\sigma<h<Q$. In a small interval around its ordinate at least one pole of $A/(w-1)-F_*(w)$ lies within $h$ of $2+iv$. Only finitely many poles can enter these disks. For distinct poles the equality of the two squared distances has at most one solution in $v$, since the real parts are all below 2. Shrink to a closed interval of positive length with one unique nearest pole $\rho_1$, its distance at most $h_1<h$, and a fixed radius $h_1<R<h$ separating it from all others. Subtract the simple pole, of nonzero residue $AU(\rho_1)$. The remaining Taylor coefficients are $O(R^{-k})$ uniformly by Cauchy's bound on the compact family of circles. Thus the pole term of magnitude at least $AU(\rho_1)h_1^{-k-1}$ dominates both the remainder and the $O(Q^{-k})$ deletion error. The grid meets this bounded interval at every large order. This gives the lower rate $Q/h$, and then $Q/(2-\Theta_*)$ by taking the supremum.

Finally (11) and the reverse triangle inequality show that $Q^k(\operatorname{av}_{S_k} B_{d,k}^2)^{1/2}$ differs from $Q^k B_{*,k}$ by at most $e^{o(k)}$ as an upper bound. An exponential baseline dominates this error, and a subexponential baseline gives the limit 1 after the additive normalization. This proves (12).

## 5. Exact separation of the two remaining assertions

For allowed $d$ let $\Theta^{\mathrm{tw}}_d$ be the supremum of the real parts of nontrivial zeros of the **twisted** family $L(s,\xi\chi_d)$, $\xi\bmod M$. Each such supremum is at least $1/2$ by reflection. Set
$$
 \mathcal U:\quad \Theta_*=1/2,\qquad
 \mathcal I:\quad \inf_{d\ \mathrm{allowed}}\Theta^{\mathrm{tw}}_d=1/2 .
$$
Here $\mathcal U$ denotes untwisted GRH. It is distinct from the manuscript's weighted arithmetic hypothesis called U.

**Theorem 4.** For the exact predicates at [S1 Targets](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Weighted/S1/Targets.lean) and [S2 Targets](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Weighted/S2/Targets.lean),
$$
 \text{selected S1}\quad\Longleftrightarrow\quad
 \text{selected S2}\quad\Longleftrightarrow\quad
 \mathcal U\ \land\ \mathcal I . \tag{14}
$$
The rich S1 target is equivalent to $\mathcal U$ together with
$$
 \forall s>0,\qquad
 \{d\ \mathrm{allowed}:\Theta^{\mathrm{tw}}_d\le1/2+s\}
 \text{ is CountRich}. \tag{15}
$$
Here CountRich means at least $X^{1-\epsilon}$ elements up to $X$ for arbitrarily large $X$ at every $0<\epsilon<1$. A positive null sequence of $s$ suffices. The power-saving exceptional count for fixed rectangles is used for the rich assertion.

Here avoidance at $(b,T)$ means that none of the twists for that prime has a zero in the critical strip with $\Re s\ge b$ and $|\Im s|\le T$. Both boundary equalities are included.

**A one-sided pole test.** Let $b=1/2+s<1$, $s>0$. Suppose $d$ avoids at $(b,0)$ and $E_d(Y)\le CY^{3s}$ cofinally with $C$ fixed. Then
$$
 U(\rho)=V_d(\rho)\quad\text{at every }\Re\rho>b \tag{16}
$$
in the open critical strip, where $V_d$ is total twisted multiplicity. Indeed the residue at $\rho$ in (8) is
$A(U(\rho)-V_d(\rho))/[\rho(1-\rho)]$.
This follows by summing logarithmic derivatives **before** selecting poles. For $g(u)=e^{(1-b)u}R_d(e^u)$ the transform $H_d(s+b)$ has positive real residues at its real poles in the right half-plane, because real twisted zeros there have been excluded. If a surviving pole $\rho$ had $\Re\rho>b$, fix $b<\theta<\Re\rho$ and $1<c<3/2$ with $3s<c(2\theta-1)$. The Cauchy–Schwarz estimate in §3 gives a cofinal upper
$C^{1/2}(2\theta-1)^{-1/2}Y^{(3s-c(2\theta-1))/2}$
for the logarithmic window at exponent $\theta-b$ of this shifted $g$, with $U=c\log Y$ and $\delta=3/(2c)-1$. Its growth is $O_d(e^{2u})$ and $0<\theta-b<1$. The localized Landau theorem would exclude $\rho-b$, a contradiction. This proves (16).

**Selected targets.** From selected S1, for an alleged untwisted right zero $\rho$ choose $1/2<b<\Re\rho$, $\kappa=3(b-1/2)$ and $T=|\Im\rho|$. Its chosen $d$ satisfies (16), while avoidance gives $V_d(\rho)=0<U(\rho)$. Thus $\mathcal U$ holds. Now for each $s\in(0,1/2)$ apply selected S1 with $\kappa=3s$, $b=1/2+s$, $T=0$. Equality (16) and $\mathcal U$ imply $\Theta^{\mathrm{tw}}_d\le b$ at this $d$, giving $\mathcal I$.

Conversely, assuming $\mathcal U$ and $\mathcal I$, for any S2 request $1/2<\beta<1$, $T\ge0$ choose $d$ with $\Theta^{\mathrm{tw}}_d<\beta$ and $\max(1/2,\Theta^{\mathrm{tw}}_d)<\theta<\beta$. Avoidance at $(\beta,T)$ follows. The signed version of (9) yields $|R_d(x)|\ll_{d,\theta}x^{\theta-1}\le x^{\beta-1}$ eventually, with the fixed constant absorbed on a tail. This is S2. Finally for any S1 request $\kappa>0,b>1/2,T\ge0$, use S2 at $1/2<\beta<\min(1,b,1/2+\kappa/3)$. The returned $d$ avoids at $(b,T)$ and $[R_d(x)]_+\le x^{\beta-1}$ eventually. Its energy is at most $Y^{3(\beta-1/2)}/(2\beta-1)$ eventually, giving S1.

**Population.** Removing any fixed power-saving exceptional set preserves CountRich. For a requested loss $\epsilon$, start at a loss strictly less than both $\epsilon$ and the exceptional exponent saving, and take $X$ large. Thus rich S1 implies selected S1 by fixed-rectangle avoidance, hence $\mathcal U$. Apply (16) on the rich set remaining after excluding failure of avoidance at $(1/2+s,0)$ to get (15). Conversely, with $\mathcal U$ and (15), choose $0<s<\min(1/2,\kappa/3)$ and $1/2+s<\theta<\min(1,1/2+\kappa/3)$. Every prime counted in (15) at $s$ satisfies the signed version of (9) at $\theta$, sufficient for Good$(\kappa,d)$. The constants may depend on $d$.

The infimum in $\mathcal I$ does not require one prime for all tolerances. It does require one fixed prime for **all heights at a given tolerance**. The moving-block theorems (7) and (12) detect $\mathcal U$ alone.

## 6. One positive prime test per avoidance rectangle

A diagonal version of [S12 §5](../study/continuation/S12.md) further isolates $\mathcal U$. For integer $r\ge16$ put $b_r=1/2+1/r$. Choose $d_r$ avoiding $(b_r,r)$, possible for each $r$ by the fixed-rectangle theorem. Put
$$
 P_{r,k}= A\left(\frac{r-b_r}{r-1}\right)^{k+1}
 -\frac{2(r-b_r)^{k+1}}{k!}
 \sum_{\substack{p\ \mathrm{prime},\ p\equiv1\pmod M,\ \chi_{d_r}(p)=-1\\
 k/(2(r-1))\le\log p\le2k/(r-1)}}
 \frac{(\log p)^{k+1}}{p^r}.
$$

**Proposition 5.** The following property is equivalent to $\mathcal U$. For an unbounded set of integers $r$ and one such $d_r$ for each, there are arbitrarily large integers $n$ such that
$$
 P_{r,k}\le n\qquad(n\le k\le n+\lfloor\log\log n\rfloor). \tag{17}
$$
If $\mathcal U$ holds, every such $r,d_r$ works. No all-height twisted conclusion follows from this argument.

**Proof.** Fix $r,d_r$ and abbreviate $R=r-b_r$. Let $f(w)=A/(w-1)-F_{d_r}(w)$, with the singularity at one removed. The difference between $P_{r,k}$ and $R^{k+1}[z^k]f(r-z)$ tends to zero exponentially in $k$. For prime powers this follows from the integration by parts of §4 with $r$ in place of 2 and ratio $R/(r-1/2)<1$. For the tails use the same integer log bands with bound $2e(j+1)^{k+1}e^{-(r-1)j}/k!$. With $r$ fixed their normalized root upper limits are bounded by
$$
 \frac R{r-1}\max\{e^{1/2}/2,2/e\}<1,
$$
by the factorial bound $k!\ge(k/e)^k$, monotonicity on the lower tail and geometric decrease on the upper tail.

The closed disk $|r-w|\le R$ lies in $\Re w\ge b_r,\ |\Im w|\le r$. Hence every pole in it is untwisted with strictly positive real residue $A U(\rho)$, even for complex $\rho$. This is a statement about $f$, whose residues differ from those of (8). If the open disk has no poles, subtract the finitely many simple boundary poles and use Cauchy's estimate at a slightly larger radius. The normalized coefficients are bounded, proving (17).

If an interior pole exists, let $l<R$ be the least pole distance. Subtract the finitely many nearest poles and take a Cauchy radius strictly between $l$ and the next pole distance, smaller than $R$. After division by $(R/l)^{k+1}$ we obtain
$$
 \frac{P_{r,k}}{(R/l)^{k+1}}=
 W_k+O(q^k),\qquad
 W_k=\sum_{|r-\rho|=l} A U(\rho)\left(\frac{l}{r-\rho}\right)^{k+1},\quad 0<q<1 .
$$
The phases are distinct, $W_k$ is real by conjugation and $|W_k|\le M_0:=\sum A U(\rho)$ on this circle. On every block of length $J$, geometric summation gives mean at least $-O(1/J)$, because the constant coefficient is nonnegative, and mean square $\sum(A U(\rho))^2+O(1/J)$. Since $2[W_k]_+\ge W_k+W_k^2/M_0$, every block of some fixed length has a value bounded below by a fixed positive number. Thus (17) fails once $n$ is large. The onset and the block length may depend on $r,d_r$.

Finally every fixed untwisted right zero $\rho$ enters the open disks eventually because
$2r(\Re\rho-b_r)>|\rho|^2-b_r^2$
for all large $r$. Reflection rules out left zeros as well. This proves the equivalence. The order of choices is $r$, then $d_r$, then arbitrarily late blocks in $k$. Controlling only one block at a prime that changes with $k$ does not meet it.

**Residual problem.** A proof of (17) would already give untwisted GRH and hence RH. To close the literal selected-prime targets one must also prove $\mathcal I$, or an estimate giving that consequence. The independent family bound (2) controls fluctuations about the shared progression error. For $x>D$ its square-root denominator is capped at $\sqrt D$, even with arbitrarily many powers of the logarithm. It cannot provide a power of $x$ on a cofinal sequence for one fixed $d$.

## 7. Finite checks

[Prime_checks.py](Prime_checks.py) uses a finite model of (3) through $2^{22}$ with $D=10^6$, keeping all 82 contributing prime powers and the 16 allowed primes in $[D,2D]$. The finite centering uses the sum of those same coefficients divided by their indices. On consecutive breakpoints the difference has the form $a/x+b$. Up to $D$, the squared normalized difference $x(a/x+b)^2$ is convex in $x$. Above $D$ it is convex in $1/x$. Thus for this model with $B=0$ it suffices to check 1, $D$, the support points and the limiting value zero. The largest observed ratio of this maximum in absolute normalized units to its dyadic upper was 0.504051471533. The program also checks the Mellin coefficient signs and index shifts up to order 6 at two frequencies. These numerical tests concern the finite identities only.
