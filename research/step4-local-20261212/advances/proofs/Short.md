# A shrinking interval of inert primes and a logarithmic grid

**S1 and S2 · separate analytic route**

The interval used for the calculation on page 6 of the study plan can shrink in relative length. The test below needs only the primes in that interval, no zero data, no centering constant, and $O(\log X)$ real linear statistics. The smoothing and the use of absolute values matter. The result gives a necessary and sufficient test. It leaves the upper estimate on those statistics open.

## 1. A finite statistic

Use [Prime §1](Prime.md) and [S12 §2](../study/continuation/S12.md). Take one allowed prime $d$ throughout. Let $\Theta_d$ be the supremum of the real parts of nontrivial zeros with unequal total twisted and untwisted multiplicities. Set $T=\log X$, $N=\lceil 2T\rceil$, and, for $T>1$, choose
$$
 \delta=\tfrac18\exp(-\sqrt{\log T}),\qquad q=e^\delta,\qquad
 h=\delta/(32N).
$$
For $x>1$ define the compact ramp
$$
 D(x)=A x q(q-1)\delta-
  2\sum_{\substack{x<p\le q^2 x\\ p\equiv1\bmod 18480\\ (p/d)=-1}}
   (\log p) w_q(p/x),\qquad
 w_q(v)=\begin{cases}
 q(1-1/v)&1<v\le q,\\
 q^2/v-1&q<v\le q^2,\\
 0&\text{otherwise}.
 \end{cases}
$$
In this formula $p$ runs over primes, $A=1/3840$, and $q$ is held fixed as $x$ varies within the calculation. Let $U$ be the sum of $N$ independent uniform variables on $[0,\delta/N]$. Use the $32N+1$ samples
$$
 D_j=\mathbb E D(Xe^{jh+U}),\qquad
 B_X=\max_{0\le j\le32N}|D_j|.
$$
All primes used lie in $(X,Xe^{4\delta}]$, a subinterval of $(X,X+X\exp(-\sqrt{\log\log X})]$ since $e^u-1\le 2u$ for $0\le u\le1/2$. This statistic is finite. For example the distribution function of $U$ is
$$
 \frac{(N/\delta)^N}{N!}
 \sum_{l=0}^N (-1)^l\binom Nl [u-l\delta/N]_+^N .
$$
It follows by cutting the simplex by the $N$ coordinate upper bounds. The weights on partitioning at $\log(p/X)-jh-i\delta$ for $i=0,1,2$ integrate polynomials and polynomials times $e^u$ only. The sample count does not bound the number of primes or the bit complexity of evaluating their weights.

**Theorem.** With no real-axis avoidance or rightmost-zero hypothesis,
$$
 \boxed{\quad\lim_{X\to\infty}
 \frac{\log(X^{1/2}+B_X)}{\log X}=\Theta_d.\quad} \tag{1}
$$
If $\Theta_d\le b$ for some $1/2<b<1$ then $B_X=O_d(X^b)$. If $\Theta_d>b$ then $B_X/X^b\to\infty$.

There is also a **shorter prescribed interval at a fixed target**. Write
$$
 D_0(v)=(1-v)\max\left(2,\min\left(\frac3{2-v},\frac3{3v-1}\right)\right).
$$
For given $1/2<b<1$ take $\delta=1/(8T^c)$, where $0<c\le1/D_0(b)-1$. Use the same definitions otherwise. The last two assertions still hold, and (1) holds with both sides replaced by their maxima with $b$. For example at $b=3/4$ one may take $c=2/3$, using just the primes in $(X,X+X/(\log X)^{2/3}]$. The shortening slows down as $b$ approaches one half.

## 2. Analytic inputs and the exact centered difference

The two inputs are the absolutely convergent signed expansion of S12 (3) and the classical [Iwaniec–Kowalski density estimate, Theorem 10.4](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/ik_chapter_10.pdf#page=12). The latter gives, for fixed $d$ and $1/2<v<1$,
$$
 \#\{\lambda:\Re\lambda\ge v,\ |\Im\lambda|\le H\}
 \ll_{d,v,\epsilon} H^{D_0(v)+\epsilon}\qquad(H\ge2). \tag{2}
$$
Indeed use the primitive inducing characters of the two finite families, bounded conductors for fixed $d$, and conjugation for the negative ordinates. Each surviving site is a zero of a member of the union. One can first move $v$ slightly to the left for boundary conventions and then absorb the cost by continuity. In particular $D_0(v)<1$ and $D_0$ decreases strictly for $v>1/2$.

Put $P(x)=xR_d(x)$. The exact identity with the full coefficients $\lambda_d(n)$ of S12 is
$$
 -P(q^2x)+(q+1)P(qx)-qP(x)
   = A x q(q-1)\delta - \sum_n\lambda_d(n)w_q(n/x).
$$
Both affine terms cancel below $x$. Between $x$ and $qx$ the coefficient of $\lambda_d(n)$ is $qx/n-q$, and between $qx$ and $q^2x$ it is $1-q^2x/n$. The centering term is zero and the log term gives the displayed main term. All even prime powers except those of $d$ vanish. The contribution at $d$ is $O_d(\log X)$, and the other higher powers cost $O(X^{1/3}\log^2 X)$ by direct counting, uniformly for the indicated arguments.

By the zero expansion with coefficients $r_\lambda=A m_\lambda/(\lambda(1-\lambda))$ the samples have the expression
$$
 D_j=\sum_\lambda r_\lambda X^\lambda
       L_q(\lambda) K_N(\lambda)e^{\lambda jh}
       + O_d(X^{1/3}\log^2 X), \tag{3}
$$
where
$$
 L_q(w)=-(q^w-1)(q^w-q),\qquad
 K_N(w)=\left(\frac{e^{w\delta/N}-1}{w\delta/N}\right)^N.
$$
The elementary terms at zero cost $O_d(1+\log X)$. Coincident sites with equal multiplicities are absent. On the open strip $L_q$ never vanishes. It is uniformly bounded there and for each fixed site $L_q(\lambda)/\delta^2\to\lambda(1-\lambda)$. Also $|K_N|\le e^\delta$ and $K_N(\lambda)\to1$ at any fixed site, by the support of $U$. Absolute summability proves $B_X\ll_d X^{\Theta_d}$. In the absence of a signed site at or to the right of $b>1/2$, dominated convergence gives $o(X^b)$ as well.

## 3. Separating a single surviving pole

Fix any site $\rho$ of real part $\sigma>1/2$ for the universal interval, or $\sigma>b$ for the power of logarithm version. Choose $1/2<v<\sigma$, with $v>b$ in the second case. Put $H=16N/\delta$. If $|\Im w|>H$ and $0<\Re w<1$, then
$$
 |K_N(w)|\le\left(\frac{(1+e^{\delta/N})N}{H\delta}\right)^N\le4^{-N}.
$$
Thus the entire omitted tail in each sample is $O_d(X4^{-N})$ by absolute convergence. The terms of real part below $v$ cost $O_d(X^v)$.

Among the remaining sites let $\mathcal S$ contain all except $\rho$, which is included in the height range eventually. By (2) there is a fixed $\nu>0$ for which $m=|\mathcal S|\ll T^{1-\nu}$. For the universal interval $H=T^{1+o(1)}$. In the second case $(1+c)D_0(v)<1$ by strict decrease, even when $c=1/D_0(b)-1$. In particular $m<32N$ eventually.

Use a polynomial **only in the proof**
$$
 Q(z)=\prod_{\lambda\in\mathcal S}
       \frac{z-e^{\lambda h}}{e^{\rho h}-e^{\lambda h}}
      =\sum_{j=0}^m c_j z^j.
$$
At the fixed site $\rho$ the distance to every other distinct site is bounded below by some $u_\rho>0$ by local finiteness. For $|\Im\lambda|\le H$ we have $|(\lambda-\rho)h|\le1$ eventually, since $Hh=1/2$ and $\rho$ is fixed. For $|z|\le1$, $|e^z-1|\ge(3-e)|z|$ by the series. Consequently each denominator has modulus at least $(3-e)h u_\rho$ and
$$
 \sum_{j=0}^m |c_j|\le(C_\rho/h)^m=\exp(o(T)).
$$
The last step uses $\log(1/h)=O(\log T)$ and the strict power saving on $m$. No separation between two non-target zeros is used.

Apply this coefficient list to (3). The retained terms other than $\rho$ vanish exactly. All errors together are $O(X^{v+o(1)})$ while the target has modulus $(A|m_\rho|+o(1))\delta^2 X^\sigma$. Since $\delta=X^{-o(1)}$,
$$
 B_X\ge X^{\sigma-o(1)}
$$
for **every** sufficiently large real $X$. Taking the supremum over fixed sites proves both forms of (1). When no site exceeds the specified baseline the upper bound and baseline already suffice.

## 4. Consequences and limits

For each $b$ it suffices to find a single allowed prime avoiding the requested closed rectangle such that $B_X\le X^{b+o(1)}$ cofinally on the corresponding short supports. By the theorem this is equivalent to $\Theta_d\le b$. Requiring this for each rectangle is equivalent to selected S1 and S2 by [Prime §5](Prime.md). One may replace the maximum by the absolute mean or the root mean square of the same samples since there are $X^{o(1)}$ of them. A signed mean has no such justification.

This improves the relative support of the absolute fixed-width test in the 11 December note, §7a (not included) and makes the sample grid explicit. It also lets the ratio in [Grid §3](../study/continuation/Grid.md) approach 1. The proof is one of detection. It does not prove that the local prime sums are small, or that a prime good at bounded heights suffices for all heights.
