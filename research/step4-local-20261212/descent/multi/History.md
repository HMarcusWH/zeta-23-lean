# Can the earlier square lengths determine the next signed block?

**Result.** Even if every earlier square block is known exactly, very small real changes in the multiplicities of actual Euler factors can independently move **every entry of the next block** at exponential rate $1/2$. Each changed prime keeps the same multiplier at all its powers. Section 6 shows that even all future squares can remain unchanged outside the chosen blocks. All prime locations and the signs of the prime weights are preserved. The proof uses a prime counting theorem solely to place enough nodes for the counterexample. No zero hypothesis is used.

The changes need not give integer Euler multiplicities or preserve the completed functional equation. Thus this is a limitation on certificates uniform under the stated changes. It does not give a different conclusion about the zeros of zeta.

## 1. Statement

For $M=m^2$, $K_M=\lfloor M/\log M\rfloor$ and $0\le j<m$, let
$$
 f_{M,j}(t)=D^j(D^2-1/4)\sin^{2K_M}(\pi t/M),\qquad
 r_{M,j}(s)=\int_{\mathbb R} f_{M,j}(x) f_{M,j}(x+s)\,dx .
$$
The probe is supported on $[0,M]$. We start at $m=3$, and set $r_{M,j}=0$ outside $[-M,M]$. Use the causal measurement $Z_{M,j}=\langle f_{M,j},C f_{M,j}\rangle$ in [Contour](../../dual/contour/Contour.md). In the prime part of $C$, replace a prime multiplicity 1 by $1+\delta_p$. The exact change is
$$
 D_{M,j}(\delta)=\sum_p\delta_p\log p\sum_{\ell\ge1}p^{-\ell/2}
                      r_{M,j}(\ell\log p).                              \tag{1}
$$
This follows equally by replacing $\zeta(z)$ on $\Re z>1$ by
$\zeta(z)\prod_p (1-p^{-z})^{-\delta_p}$ with the absolutely convergent logarithm, and taking the negative logarithmic derivative. In the formal physical energy with the remaining channels fixed the change is $-2D_{M,j}$.

Let $L=n^2\to\infty$ and choose **any** $H=H(L)\ge0$ with $H=o(L)$. There is $b_L=\exp(L/2-o(L))$, independent of the requested entries, with the following property. For every $v\in[-1,1]^n$ one can choose real $\delta_p$, supported on $H<\log p\le L$, with $|\delta_p|\le e^{-H-\sqrt L}$, such that
$$
 \boxed{\quad D_{M,j}=0\quad(3\le m<n,\ 0\le j<m),\qquad
                D_{L,j}=b_L v_j\quad(0\le j<n).\quad}                  \tag{2}
$$
In particular all prior measurements can agree with the actual ones. The changes also vanish on every causal lag through $H$. On $\Re w\ge1/2$ the **difference** of logarithmic derivatives has modulus $O((1+L)^2 e^{-H-\sqrt L})$, by summing $\log p/(p-1)$ over the allowed primes and bounding by the sum over integers. This gives simultaneous control at every right-hand contour node, including nodes shared between different orders or lengths. A fixed number of derivatives costs only further polynomial factors.

Thus even subexponentially accurate information on that half-plane together with these exact earlier data does not suffice in this enlarged class. One can choose $H$ to dominate any prescribed sublinear log-precision. Section 6 gives a single perturbation for infinitely many prescribed changes. Section 7 explains the one-sided consequence.

## 2. Dual formulation and analytic bounds

Choose an integer $m_0\to\infty$ such that $M_0=m_0^2=o(L)$ and $M_0-1>H$, for example $m_0=\lceil\sqrt{H+\sqrt L}\rceil+1$. Use primes in $M_0-1<\log p\le L$. All earlier $m<m_0$ are then automatically invisible. For real coefficients $\lambda_{M,j}$ over $m_0\le m\le n$, normalized to maximum absolute value one, define
$$
 G(s)=\sum_{M,j}\lambda_{M,j}e^{(s-M)/2} r_{M,j}(s),\qquad
 V(s)=\sum_{\ell\ge1} e^{-(\ell-1)s}G(\ell s),\qquad s>0.
$$
Write
$$
 \mathcal B=\sum_{M_0-1<\log p\le L}\frac{\log p}{p}|V(\log p)|.
$$
We will prove, uniformly over the coefficients,
$$
                     \mathcal B\ge \exp(-o(L)).                        \tag{3}
$$
This is the support function of the image of the prime cube $|\delta_p|\le1$ under the rows $e^{-M/2}D_{M,j}$, in direction $\lambda$. The identity follows by summing (1), including all powers. If the lower bound is $a_L\le1$, the image contains the entire $\ell^1$ ball of radius $a_L$ by finite-dimensional separation, since that ball has support function $a_L\|\lambda\|_\infty$. Use a vector zero before $n$ and equal to $a_L v/n$ there. Scale the cube by $e^{-H-\sqrt L}$ to obtain (2) with $b_L=e^{L/2-H-\sqrt L}a_L/n$.

Here are elementary bounds used repeatedly. Eventually the largest mode $2\pi K_M/M$ is below one and the absolute Fourier coefficient sum of $f_{M,j}$ on its defining interval is at most 2, uniformly in $j<m$. Thus $|r_{M,j}(s)|\le4M$ and $|G(s)|\ll(1+s)^2$ by summing $e^{-(M-s)/2}$ for squares $M\ge s$, or simply for all integer $M\ge s$ with $\sqrt M$ rows. On $0<s<M$ the analytic branch of $r_{M,j}$ extends to an entire function of $z$, bounded by
$$
            4(M+|z|)e^{|\Im z|}.                                      \tag{4}
$$
Indeed parametrize the convolution integral by $x=u(M-z)$, $0\le u\le1$, using the trigonometric polynomials at $x,x+z$. The imaginary parts have absolute values adding to $|\Im z|$. For $s>M$ use the zero branch.

### Recovering continuous values from prime samples

For large $M$, in any fixed subinterval of positive length within $[M/2-2,2M+2]$ lying above $M_0-1$, we can select $d+1$ well-spaced nodes $\log p$, with $d=\lceil C M/\log M\rceil$ for fixed $C$. Use the middle thirds of $d+1$ equal subdivisions. Their prime weights $\sum\log p/p$ are each $\gg 1/d$. This follows from the [classical PNT error, for example Fiori, Kadiri and Swidinsky](https://arxiv.org/abs/2204.02588) for $\psi$, since powers of exponent at least two contribute $O(\sqrt x\log^2 x)$ up to $x$ and $e^{-c\sqrt M}$ beats every fixed inverse power of $M$. Consequently a node in each has $|V(\log p)|\le C' d\,\mathcal B$. Here and below we may include primes beyond $e^L$ in the selection since $V$ there is zero.

We use the following elementary continuation estimate. Suppose the selected real interval has fixed length, and a branch $W$ is analytic on a disk of radius $M$ about a point at bounded distance from the interval, with modulus $\le e^{C_1 M}$ there. On any disk of fixed radius about that center, for each fixed $A>0$,
$$
             |W(z)|\le e^{o(M)}\max_i |W(\log p_i)|+e^{-AM}.           \tag{5}
$$
Choose $C>C_1+A+2$ above. The degree-$d$ Taylor approximation has error $\le e^{C_1M}O((C_2/M)^{d+1})$ on the fixed disk enlarged to include the nodes. Lagrange interpolation of the polynomial costs at most $(C_3 d)^d 2^d/d!=e^{o(M)}$ in the maximum sample norm by the separation $\gg 1/d$. This gives (5) with uniform constants for the fixed interval sizes used below.

Every branch of $G$ on an integer unit interval within $[M/2-1,2M+1]$ meets this growth condition by (4) and $\sum_N N^{3/2} e^{-N/2}<\infty$, summing over all positive integer lengths $N$. Also $|V(s)-G(s)|\ll(1+s)^2e^{-s}$ there. Applying (5) on those unit intervals when $M\ge4 M_0$ gives
$$
 \sup_{M/2\le s\le 2M}|G(s)|
          \le e^{o(M)}\mathcal B+e^{-M/3}.                             \tag{6}
$$
For an interval ending or starting at a square use its own branch. The values agree at the ends. For lengths below $4M_0$ we will need a separate argument, since the sample interval starts at $M_0-1$.

## 3. Separating all orders and neighboring lengths

Fix a large square $M=m^2$ and an order $0\le j<m$. For this section put
$$
 T=(\log M)^3,\quad p=p(x)=1/2+iT(2+x),\quad
 q=\lceil10\log M\rceil,\quad w(x)=(1-x^{2q})^M .
$$
The letter $p$ here is a complex coordinate. Define
$$
 A_N(p)=\frac{(2K_N)!(\pi/N)^{2K_N}(p^2-1/4)}
 {p\prod_{a=1}^{K_N}(p^2+(2\pi a/N)^2)}.
$$
The [sine transform formula](../../dual/contour/Contour.md) gives, for $N=r^2$ and $k<r$,
$$
 \int_0^N e^{(p-1/2)s}e^{(s-N)/2}r_{N,k}(s)\,ds
 =e^{iT(2+x)N}(-p^2)^k A_N(p)^2 + E_{N,k}(x).                         \tag{7}
$$
For real $x\in[-1,1]$ the error is bounded by
$$
 |E_{N,k}(x)|\ll e^{-N/2}\left(N+|p|^{2k}|A_N(p)|^2\right).
$$
Indeed the integral on the whole line is $e^{-N/2}(-p^2)^k A_N(p)^2(e^{pN}+e^{-pN}-2)$. The negative half costs $O(N e^{-N/2})$. We will deform only the leading term.

There is a polynomial $P=P_{M,j}$ of degree $\le2m$ satisfying
$$
 \int_{-1}^1 w(x)P(x)(-p(x)^2)^k\,dx=\mathbf1_{k=j}\quad(0\le k<m),
 \qquad \sup_{|z|\le 3}|P(z)|\le e^{O(m)}.                              \tag{8}
$$
On polynomials $Q$ of degree $\le2m$, use the functional $(-1)^j[p^{2j}]Q(-2+(p-1/2)/(iT))$. It is bounded by $\sup_{|z|\le3}|Q(z)|$ by Cauchy's estimate at radius one. The latter is at most $e^{O(m)}\|Q\|_{L^2(w)}$. In fact $w\ge1/2$ on $[-1/2,1/2]$. Subdivide this interval into $2m+1$ equal parts and choose a value of size $O(\sqrt m)\|Q\|_{L^2(w)}$ in each middle third by averaging. Lagrange interpolation as in (5) gives the bound. Represent the functional by the weighted inner product and conjugate the representing coefficients to write it as the integral with $P$. The same norm estimate applied to the representing polynomial proves (8).

Define a linear functional by the bounded kernel
$$
 \mathcal K_{M,j}(s)=\int_{-1}^1
     \frac{w(x)P(x)}{A_M(p(x))^2}\,e^{iT(2+x)(s-M)}\,dx .               \tag{9}
$$
We prove
$$
 \begin{split}
 \sup_s |\mathcal K_{M,j}(s)|&\le e^{o(M)},\\
 \int_{M/2}^{2M}\mathcal K_{M,j}(s)G(s)\,ds&=\lambda_{M,j}+o(1).
 \end{split}                                                         \tag{10}
$$
All bounds are uniform in the normalized coefficients, $L$, and $j$.

### Rational factors on the contour

Work on $|\Re x|\le1,\ |\Im x|\le\delta=1/(100q)$. Here $T\le|\Im p|$ and $|p|\le4T$. No rational factors or their reciprocals have poles there. Throughout this rectangle
$$
 |A_M|+|A_M|^{-1}\le e^{o(M)},\qquad
 |A_N/A_M|\le \exp\big(C |N-M|\log M\big)\quad (M/2\le N\le2M,\ N\ne M).
                                                                         \tag{11}
$$
For the first bound Stirling costs $O(K_M\log\log M+\log M)$ in the absolute logarithm, including the denominator. For the second, changing $K$ by one costs $O(\log M)$, and $|K_N-K_M|\le C|N-M|$. For the common factors changing the length between these comparable values costs at most $C K_M |N-M|/M$ by differentiating the logarithms at fixed indices. This proves (11). We also have
$$
 |p|^{2k}|A_N(p)|^2\le C \quad(N\ge M/2,\ k<\sqrt N),\qquad
 \sum_{N\ge M/2}\sum_{k<\sqrt N}\sup_x |p|^{2k}|A_N(p)|^2=O(1).          \tag{12}
$$
For instance each denominator factor has modulus $\ge|p|^2/2$, the numerator factorial times $(\pi/N)^{2K_N}$ is at most $(2\pi K_N/N)^{2K_N}$, and the factor outside the product is $O(|p|)$. This gives a summable bound $e^{-K_N}$ for all sufficiently large $M$, even summing over all integers $N$.

### Horizontal and vertical integrals

For the indicated strip $|w|\le 2$ for all large $M$. If $|\Re x|\le1/2$, use $M|x|^{2q}=o(1)$. Otherwise the argument of $x^{2q}$ modulo $2\pi$ has magnitude at most $4q\delta$, and its modulus is at most $(1+\delta^2)^q=1+o(1)$, so $|1-x^{2q}|\le1$. On the two vertical sides one has $|w|\le(1/10)^M$ by $|1-(1+iv)^{2q}|\le e^{2q|v|}-1$ for $|v|\le\delta$.

The first line of (10) follows from (8), (9), (11). Move the integral in (9) to the horizontal side giving the factor $e^{-T\delta|s-M|}$. To ensure integrability even for arbitrarily large $L$, on a vertical segment use $|1-x^{2q}|\le 3q|\Im x|$ and retain four powers before bounding the others by $1/10$. Integration gives
$$
 |\mathcal K_{M,j}(s)|\le e^{o(M)}
 \left(e^{-T\delta|s-M|}+\frac{e^{-2M}}{(1+|s-M|)^5}\right).             \tag{13}
$$
Indeed $\int_0^\delta (3qu)^4 e^{-T u|s-M|}du$ has this inverse fifth-power decay up to a polynomial in $q$, absorbed in $e^{o(M)}$. Thus lags outside $[M/2,2M]$ cost $o(1)$ against $G$ or any subsum of $G$, by the polynomial bound in §2. Lengths $N<M/2$ can be discarded for that reason before evaluating on the full positive axis.

Apply (7) for $N\ge M/2$. By (8), (11), (12) the total error after integration is $e^{-M/4+o(M)}$. The terms with $N=M$ give exactly $\lambda_{M,j}$ by (8). When $N\ne M$, move the remaining integral to the horizontal side giving $e^{-T\delta|N-M|}$. The vertical costs sum to $o(1)$ by (8), (11), (12) and the side bound on $w$. For comparable lengths the horizontal cost per row is at most
$$
 \exp\!\left[O(\sqrt M\log\log M)+C|N-M|\log M
                    - T\delta|N-M|\right].
$$
The square spacing gives $|N-M|\ge\sqrt M$, and $T\delta\gg(\log M)^2$, so the sum tends to zero. For $N>2M$ use (12) and $e^{o(M)-T\delta M}$ directly. This proves the second line of (10) after truncating again by (13).

If a coefficient of modulus one occurs at a length $M\ge4M_0$, (6) and (10) prove $\mathcal B\ge e^{-o(M)}$. This is uniform as $M\to\infty$ and hence gives (3) in this case.

## 4. The first active lengths

It remains to treat a maximizing length $M_0\le M<4M_0$. An exponential loss in $M$ is affordable here. We show
$$
                  \max_j|\lambda_{M,j}|
                  \le e^{(4+o(1))M}\mathcal B+o(1).                   \tag{14}
$$

Truncate the definition of $V$ at $1\le\ell\le20$ in $|s-M|<1/50$. The error on the real axis is at most $e^{-19M}$ by the polynomial bound on $G$. On each side of $M$ the truncated sum is analytic with a separate entire continuation. Indeed the only possible breaks are at $N/\ell$ for integral $N$ and $\ell\le20$, and the distance from $M$ is either zero or at least $1/20$. Each branch has modulus at most $e^{C_1 M}$ on the complex disk of radius $M$ about $M$ by (4), with an absolute constant absorbing the fixed 20. Use prime samples on each side, say at distances in $[1/200,1/100]$. These intervals lie above $M_0-1$. Formula (5) with $A=25$ shows that both branches on $|s-M|\le1/100$ are bounded by $e^{o(M)}\mathcal B+e^{-18M}$.

In their difference, a contribution can only come from $N=\ell M$. Since $M,N$ are squares, this forces $\ell$ to be a square. We will recover the coefficients for $\ell=1$ from the Taylor series at the break. Put $z=M-s$, let $h(t)=\sin^{2K_M}(\pi t/M)$ on its defining interval, and use one-sided convolution at the left endpoint. On the active side for $0<z<M$ we have
$$
 r_{M,j}(M-z)=(-1)^j D_z^{2j}(D_z^2-1/4)^2(h*h)(z).
$$
Indeed $f_{M,j}(M-u)=(-1)^j f_{M,j}(u)$ and the required endpoint derivatives vanish, allowing differentiation of the convolution. Its first nonzero power is $z^{4K_M-3-2j}$. Hence the terms at $\ell\ge4$ vanish to order greater than $4K_M$ for large $M$, since $K_{\ell M}/K_M\to\ell$ and $j<\sqrt{\ell M}$ there. Multiplying the branch difference by $e^{z/2}$ removes the $\ell=1$ envelope. Up through order $4K_M$ its coefficients are exactly those of $\sum_j\lambda_{M,j}r_{M,j}(M-z)$.

Write $K=K_M$, $d=4K-3$, $B=(2K)!(\pi/M)^{2K}$ and let $c_v$ be the coefficients of
$$
 Q(x)=(1-x/4)^2\prod_{a=1}^K(1+(2\pi a/M)^2x)^{-2}.
$$
The Taylor series of $r_{M,0}(M-z)$ is $B^2\sum_{v\ge0} c_v z^{d+2v}/(d+2v)!$. To check, take the causal transform of $h*h$ with the differential factor $(p^2-1/4)^2$. This gives $(1-e^{-pM})^2 A_M(p)^2$. Its expansion at positive infinity in powers of $1/p$ is $B^2p^{-(d+1)}Q(p^{-2})$. Each coefficient is the corresponding derivative at zero, by Taylor expansion of the analytic germ on a small positive interval and exponential decay of the tail. This also proves the claimed vanishing orders for $j>0$.

For $0\le k<m$, multiply the coefficient at power $d-2k$ by $(d-2k)!/B^2$. The results are
$$
             \sum_{j=k}^{m-1} c_{j-k}(-1)^j\lambda_{M,j}.
$$
Cauchy's bound on the disk of radius $1/100$ costs at most $100^d=e^{o(M)}$. Stirling gives $(d-2k)!/B^2\le e^{(4+o(1))M}$. The inverse triangular convolution uses the first $m$ coefficients of $1/Q$. Each has modulus at most $e^{O(K)}$ by the circle $|x|=1$ and $2\pi K/M<1$. This proves (14). If the maximum is one at any such length, then $\mathcal B\ge e^{-(4+o(1))M}=e^{-o(L)}$. This completes (3), and hence (2).

## 5. A finite experiment using the actual prime rows

The derivation above is asymptotic. For a finite check we use a **single coupled system**. The square lengths are $9,16,25$, with $K=4,5,7$ and all $3+4+5=12$ rows. The 12 columns are the effects of changing the following prime multiplicities, with their powers included:
$$
         59,131,331,983,3229,79,8101,211,1847,67,6079,571.
$$
Every chosen prime already occurs at the first length. None can be used solely because it enters after the old apertures. These primes were selected by a numerical pivot search on the scaled response rows. The checks use only the displayed list and directed arithmetic.


Let $R$ be this $12\times12$ response matrix in (1). For $m=3,4,5$ the program checks the floors defining $K$, and that every listed prime has logarithm in $(4,9)$. The search did not assume independent changes at a prime and its square.

### Input and exact lifting

For $\omega_k=2\pi k/M$, $-K\le k\le K$, write
$$
 d_k=\frac{(-1)^k}{4^K}\binom{2K}{K+k}(-\omega_k^2-1/4)\omega_k^j.
$$
The Fourier coefficients of $f_{M,j}$ are $i^j d_k$. Direct integration of $f_{M,j}(x)\overline{f_{M,j}(x+s)}$ gives
$$
 r_{M,j}(s)=(M-s)\sum_k d_k^2\cos(\omega_k s)
      +2\sum_{k>l}d_kd_l
          \frac{\sin(\omega_l s)-\sin(\omega_k s)}{\omega_k-\omega_l},
             \quad 0\le s\le M.
$$
In [replay.py](replay.py) all enclosures use outward rounding to units of $10^{-44}$. Machin's formula uses alternating arctangent series with 40 terms. Binary reduction for logs uses twice the atanh series up to power 95 with a geometric remainder. Integer square root encloses $p^{-\ell/2}$. For the unit complex phase reduce the angle by 128, check absolute value at most $0.4$, take 40 Taylor terms and add one unit to both sides of each component since $0.4^{40}/40!<10^{-44}$. Seven complex squarings restore the angle. Comparisons of each lag to the endpoint are strict.

Round to a center $R_0$ with entries in $10^{-18}\mathbb Z$. The script checks $|(R-R_0)_{ij}|\le10^{-18}$. For every vertex $v\in\{-1,1\}^5$ let $y=(0,\ldots,0,v)$, with seven initial zeros. The engine solves the rational LP minimizing $\|x\|_1$ under $R_0x=y$, with 24 signed split variables. For the independent goal, Python uses exact Gauss–Jordan elimination for $x=R_0^{-1}y$. The split variables with preferred signs are listed first as a basis hint. All opposite columns are retained. The [Node controller](replay.mjs) gives the pinned planner only the LP, with a two-system budget. It admits the resulting proof against the separately frozen goal and tests a goal improved by $10^{-9}$. The independent Python checker also replays both. Each implementation accepted all 32 originals and rejected all 32 changes as target mismatches.

For the lift let $\eta=12\cdot10^{-18}\|R_0^{-1}\|_\infty$. The [exact summary](records/summary.json) gives $\eta<7\cdot10^{-9}$ and
$$
 \max_v\|R^{-1} y\|_\infty
 \le \frac{\max_v\|R_0^{-1}y\|_\infty}{1-\eta}
 < 248,000,000
$$
by the Neumann series. The maximum rational optimum in 1-norm was about $1.48528\cdot10^9$. By convexity and scaling, **every** five-vector in $[-2\cdot10^{-9},2\cdot10^{-9}]^5$ is attainable on the exact new rows at 25 while preserving all seven earlier rows and keeping all changed multiplicities in $[1/2,3/2]$. See [the boxes and rational inverse](records/bounds.json). The portable proofs establish the LP optima. The derivation and lifting of the real input are separate from that replay.

To reproduce from this directory use Python, Git, Node and the [pinned checkout](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884). Choose a fresh output directory.

~~~sh
python3 -B replay.py /path/to/Encabulator /tmp/multi-replay
cmp records/summary.json /tmp/multi-replay/summary.json
~~~

## 6. One fixed perturbation for all square lengths

A weighted version gives a stronger obstruction. For large $s$ put
$$
 \psi(s)=s/(\log s)^{1/2},\qquad \chi(s)=s/(\log s)^{3/4}.
$$
Fix any sufficiently large $m_0$, $M_0=m_0^2$. There is $c>0$ depending only on $m_0$ such that **any simultaneous prescription**
$$
 |d_{M,j}|\le c\exp(M/2-2\psi(M)),\qquad m\ge m_0,\quad 0\le j<m         \tag{15}
$$
is realized by a single sequence of real changes supported on $\log p>M_0-1$, with $|\delta_p|\le e^{-\chi(\log p)}$. All $D_{M,j}(\delta)=d_{M,j}$ exactly. All smaller square blocks are unchanged. This sequence defines an absolutely convergent modification of the Euler logarithm for $\Re z\ge1$. Each moment of the change to the centered logarithmic derivative on $\Re w\ge1/2$ is absolutely summable there, by comparison with $\sum_{n\ge3} (\log n)^k e^{-\chi(\log n)}/n$ for fixed $k$. Any fixed number of such norms can be made arbitrarily small by moving $m_0$ out.

### Weighted separation

Use any finite family of coefficients supported at $m\ge m_0$, extending it by zeros to all squares. Let $M$ be a length attaining
$$
                   \max_{N,k} e^{-\psi(N)}|\lambda_{N,k}|.
$$
Rescale so that a maximizing coefficient at $M$ has magnitude one. Now $|\lambda_{N,k}|\le e^{\psi(N)-\psi(M)}$. Use
$$
  \mathcal B_*=\sum_{\log p>M_0-1}
       e^{-\chi(\log p)}\frac{\log p}{p}|V(\log p)|
$$
in place of $\mathcal B$, with $V,G$ formed from these rescaled coefficients. Only finitely many terms contribute. We give the changes to the estimates explicitly.

For $s\ge M_0-1$ the bound $\psi'\le1/8$ at large arguments gives
$$
 |G(s)|\ll (1+s)^2 e^{\psi(s)-\psi(M)}
$$
by factoring out the displayed exponential and summing $e^{-3(N-s)/8}$ for $N\ge s$. On the interval used for (6), the extra prime weight costs at most $e^{\chi(3M)}$. There $|V-G|\ll (1+s)^2e^{-s+\psi(s)+s/8}$ by the same derivative bound. Every branch in (5) still has the required growth by summability of $\sum_N N^{3/2} e^{-N/2+\psi(N)}$. Thus for $M\ge4M_0$,
$$
 \sup_{M/2\le s\le2M}|G(s)|
 \le e^{\chi(3M)+O(M/\log M)}\mathcal B_*+e^{-M/4}.                   \tag{16}
$$
Here $O(M/\log M)$ follows directly from the interpolation degree and the bound on the Lagrange coefficients in (5).

For (10) first discard **all** $N>3M$ on this local lag interval. Their absolute sum is $O(M^2 e^{-M/4})$, since
$$
 (s-N)/2+\psi(N)-\psi(M)\le(2M-N)/2+(N-M)/8 .
$$
For $N\le3M$ the coefficients have magnitude $\le e^{\psi(3M)}=e^{o(M)}$. This only changes subexponential factors in the vertical bound, the lag tails in (13) and the errors of (7). For the comparable horizontal terms use instead $|\lambda_{N,k}|\le e^{|N-M|/8}$, absorbed by the same $T\delta|N-M|$ saving. At $M$ itself all coefficients have magnitude at most one. These arguments prove (10) in the weighted setting. The actual upper from (8), (9), (11) is
$$
 \sup_s |\mathcal K_{M,j}(s)|\le \exp\big(O(M\log\log M/\log M)\big)
                         =\exp(o(\psi(M))).
$$
Combining with (16) gives $\mathcal B_*\ge e^{-\psi(M)}$ for all sufficiently large $M\ge4M_0$, with an absolute threshold independent of the family.

For $M_0\le M<4M_0$, repeat §4. In place of the old tail, the terms with $\ell\ge21$ at $|s-M|\le1/50$ are now at most $e^{-16M}$ in total, using $\psi(\ell s)\le\psi(s)+(\ell-1)s/8$. The finite 20 branches have the same $e^{O(M)}$ disk bound by the summability just noted. The extra sampling cost is $e^{\chi(3M)}=e^{o(M)}$. Consequently the two continuation errors are at most $e^{-15M}$ and the extraction still gives (14) with $\mathcal B_*$ in place of $\mathcal B$. Hence $\mathcal B_*\ge e^{-5M}$ for large $M_0$ in this range.

Undo the normalization. With $c=e^{-20M_0}$, the support function of the weighted prime cube is at least
$$
 c\max_{N,k} e^{-\psi(N)}|\lambda_{N,k}|
 \ \ge\ c\sum_{N,k} e^{-2\psi(N)}|\lambda_{N,k}|,
$$
since $\sum_{r\ge m_0} r e^{-\psi(r^2)}\le1$ for large $m_0$. This last expression is the support function for (15) in the normalized rows. Separation gives every finite prescription. For countably many rows use a diagonal convergent subsequence of prime coordinates from increasingly long finite prescriptions. Each individual row uses only finitely many prime coordinates, so all its equations survive the limit. This proves (15).

## 7. Implications for a signed upper

Even if the other square blocks **including all future ones** are fixed, (15) permits any one sufficiently late block to be moved independently at rate $1/2$. Alternatively choose all the changes in (15) positive at their allowed maxima, using a single sequence at all lengths. If RH holds, the original $|Z_{M,j}|$ are polynomially bounded. Indeed the line sum for the energy is $O(M^2)$ by one integration by parts, the Fourier coefficient bounds of §2 and the summability of reciprocal squared ordinates. The smooth terms cost $O(M)$ as in [Contour §3](../../dual/contour/Contour.md). Thus every new signed entry after the perturbation is positive at exponential rate $1/2$. If RH fails, the [one-sided lemma](../../dual/Scalar.md) and the same smooth term bound give $M^{1/2-o(1)}$ positive original entries in every sufficiently large block, which the perturbation only increases. In either case this enlarged class admits an input violating the desired sparse-exception bound at all sufficiently large squares.

In particular a uniform estimate based only on short-lag agreement, positive prime weights close to the given weights, agreement of earlier derivative blocks and low-precision right-contour data would have to distinguish these inputs. The construction leaves open proofs using exact versions of the Euler multiplicities, global analytic continuation and symmetry, or another constraint not shared by the perturbations. No counterexample to the actual zeta upper is asserted.
