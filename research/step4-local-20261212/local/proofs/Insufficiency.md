# Why positive theta and local Euler data alone do not control the moving test

**A comparison theorem, independent of RH.** Fix any height $H$ and prime cutoff $P_0$. There is an even real entire completion of order one with the same zeros as the centered Riemann xi function through height $H$, a strictly positive even theta density, and a genuine Euler product with nonnegative integer coefficients agreeing at every prime through $P_0$. Its spectrum fails the proposed subexponential upper for the moving test $q=n$, even on the short interval
$$
 I_n=[n,n+r_n],\qquad r_n=\exp(-(\log n)^2).
$$
The extra growth is visible in the modified prime sum itself. The local mixed contribution needed beyond that sum and the original archimedean formula is exponentially small.

There are two deliberate changes. Some large primes acquire multiplicity zero or two. The completion factor is changed by a nonvanishing analytic function on $\Re s>1/3$. The model does **not** have the standard zeta gamma factor or the exact prime measure. The result rules out deductions from the listed weaker data. It says nothing against a proof using the exact global compatibility of the standard completion and the integer Euler product.

## 1. Adding a quartet while keeping a positive theta density

Write $z=s-1/2$ and
$$
 X(z)=\xi(1/2+z),\qquad
 \xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
$$
Take $\delta=1/10$, $\beta=1/2+\delta=3/5$, and a fixed $\gamma>H$ sufficiently large. Choose it outside the actual ordinates by discreteness. Let
$$
 \mathcal W=\{\pm\delta\pm i\gamma\},\qquad
 Q(z)=\prod_{w\in\mathcal W}(z-w)
 =z^4+2(\gamma^2-\delta^2)z^2+(\gamma^2+\delta^2)^2.
$$
Set $Y(z)=Q(z)X(z)$. It is even and real entire of order one, and simply adds the indicated quartet. Its zero counts differ from the original by $O(1)$.

For the centered theta formula let
$$
 \Phi(u)=\sum_{m\ge1}
 (4\pi^2m^4e^{9u/2}-6\pi m^2e^{5u/2})\exp(-\pi m^2 e^{2u}).
$$
Jacobi inversion gives evenness, and each summand is positive for $u\ge0$. Applying $D^2-1/4$ to $e^{u/2}\sum_{m\ge1}\exp(-\pi m^2 e^{2u})$ and integrating by parts first for $\Re z>1/2$ gives $\int e^{zu}\Phi(u)\,du=X(z)$. The double-exponential tails then give the identity everywhere.

For $k=2,4$ the quotients $\Phi^{(k)}(u)/\Phi(u)$ are bounded below. Indeed at $+\infty$ the $m=1$ term dominates even after the indicated differentiations, and the leading ratio is $(-2\pi e^{2u})^k(1+o(1))$. Evenness handles the other tail, and the denominator stays positive on each compact interval. Hence
$$
 \frac{Q(D)\Phi}{\Phi}
 =\frac{\Phi^{(4)}}{\Phi}
 +2(\gamma^2-\delta^2)\frac{\Phi''}{\Phi}
 +(\gamma^2+\delta^2)^2>0
$$
uniformly for sufficiently large $\gamma$. The density $p_Y=Q(D)\Phi/Y(0)$ is a strictly positive even probability, with transform $Y(z)/Y(0)$ by integration by parts. Its tails are $O(\exp(C|u|-\pi e^{2|u|}))$ with fixed $C$. Thus its transform annihilates all model sites with their multiplicities. In particular its convolution with any absolutely summable exponential site series is identically zero, and it preserves the constant term of a constant-plus-site series. Positive theta annihilation and the same double-exponential tail parameter allow the new quartet.

## 2. A sparse perturbation of actual prime multiplicities

Here is the arithmetic step. It produces an Euler product on the ordinary rational primes. Define the real signed target density on $y\ge Y_0$ by
$$
 b(y)=-\sum_{w\in\mathcal W} y^{w-1/2}
     =-2(y^{-2/5}+y^{-3/5})\cos(\gamma\log y).
$$
Choose $Y_0>P_0$ sufficiently large and take successive intervals $(v,v+v^{7/10}]$ starting there. The only short-interval prime input is
$$
 \sum_{v<p\le v+v^{7/10}}\log p=(1+o(1))v^{7/10}.
$$
This follows from Huxley's prime number theorem for lengths at least $v^{7/12+\epsilon}$, as stated by [Matomäki and Teräväinen, JEMS 25 (2023), equation (1.1)](https://www.utupub.fi/bitstream/handle/10024/183097/4411198-10.4171-jems-1205-print.pdf?isAllowed=y&sequence=1#page=1). The contribution of higher powers is $O(\sqrt v\log^2 v)$. The exponent $7/10$ supplies many more primes than needed while keeping the maximum mass of the target inside any one interval $O(v^{3/10})$.

Choose $d_p\in\{-1,0,1\}$, initially zero through $Y_0$. In each interval integrate $b$ and subtract the cumulative discrepancy at its left endpoint, defined as the signed prime sum minus the target integral. Choose that common sign for successive primes until their log mass reaches the requested absolute value, and use zero for the other primes. The desired amount is $O(v^{3/10}+\log v)$, so there is enough supply. The endpoint discrepancy is at most the last log weight, hence $O(\log v)$. Inside the interval the discrepancy is $O(v^{3/10})$. Consequently
$$
 \begin{aligned}
 \sum_{p\le x} d_p\log p&=\int_{Y_0}^x b(y)\,dy+O(x^{3/10}),\\
 \sum_{p\le x}|d_p|\log p&\ll x^{3/5}.
 \end{aligned} \tag{1}
$$
In the second line sum the absolute target mass and $O(\log v)$ per interval, using $O(V^{3/10})$ intervals in each dyadic block of size $V$. In particular the number of modified primes through $x$ is $O(x^{3/5}/\log x)$, by treating primes up to $\sqrt x$ trivially.

Put $a_p=1+d_p$ and
$$
 L(s)=\prod_p(1-p^{-s})^{-a_p}\qquad(\Re s>1).
$$
The coefficients are nonnegative integers. Write $\Delta\Lambda(p^k)=d_p\log p$ and zero otherwise. The total absolute change at higher powers through $x$ is $O(x^{3/10}\log x)$ by (1), summing over $k\ge2$. For the signed measure
$$
 dE=\sum_m\Delta\Lambda(m)\,\delta_m-\mathbf1_{[Y_0,\infty)}(y)\,b(y)\,dy
$$
we thus have $E(x)=\int_1^x dE=O(x^{3/10}\log x)$. In particular the perturbation preserves the prime number theorem.

## 3. What completion the Euler product has

For $\Re s>1$,
$$
 -\frac{d}{ds}\log(L(s)/\zeta(s))
 =-\sum_{w\in\mathcal W}
 \frac{Y_0^{-(s-1/2-w)}}{s-1/2-w}
 +\int_1^\infty y^{-s}\,dE(y).
$$
The last integral continues analytically to $\Re s>1/3$ by the discrepancy bound and partial summation. Subtract the negative logarithmic derivative of $Q(s-1/2)$ from the right side. The poles cancel and the result is holomorphic on the entire half-plane. Taking a primitive, with the sign reversed and the constant fixed at a real point $s>1$, gives a holomorphic $V$ there satisfying
$$
 L(s)=\zeta(s)Q(s-1/2)e^{V(s)} .
$$
The identity first holds on the convergence half-plane and continues $L$ meromorphically to $\Re s>1/3$. In particular all four added sites lie in the domain of the continued Euler product. The function
$$
 \tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)e^{-V(s)}L(s)
$$
equals $Y(s-1/2)$ there and continues as the even entire function in §1. The factor $e^{-V}$ is chosen to obtain this completion. It is not asserted to be a product of gamma functions, to be fixed independently of the primes, or to satisfy the standard zeta normalization. Neither a global ordinary functional equation for $L$ alone nor membership in a standard class of $L$-functions follows.

## 4. The moving mixed entry

Fix real $14<a<15$ and $21<b<22$ as in the two-modulation test. Put $p=n+\lfloor\sqrt n\rfloor$ and let $f_n$ be the convolution of $p$ uniform probabilities on $[-1/n,1/n]$ and one uniform probability on each $[-2^{-l}/n,2^{-l}/n]$, $l\ge1$. It is smooth by the decay provided by arbitrarily many of its Fourier factors. Define
$$
 g_c=(D^2-1/4)(e^{icu}f_n(u)),\qquad K_n=g_a*g_b,\qquad
 \widehat K_n(w)=\int K_n(u)e^{-wu}\,du .
$$
Then $K_n$ is supported on $[-3,3]$ for large $n$, its transform vanishes at both poles, and
$$
 \widehat K_n(w)=(w^2-1/4)^2
 \prod_{c\in\{a,b\}}
 \left[
   \left(\frac{\sinh((w-ic)/n)}{(w-ic)/n}\right)^p
   \prod_{l\ge1}
   \frac{\sinh(2^{-l}(w-ic)/n)}{2^{-l}(w-ic)/n}
 \right].
$$
Removable values are one. Since $f_n$ is real even, conjugation of the second factor evaluated at $-\bar w$ gives the same transform. Thus the mixed spectral entry at displacement $t$ is $Z_Y(t)=\sum_w m_w\widehat K_n(w)e^{wt}$, now over all centered sites of $Y$. Write $Z_X$ for the original sum. The exact difference is the quartet contribution.

For the unmodified zeta completion and $t>3$, the compact explicit formula is
$$
 Z_X(t)=-\sum_m\frac{\Lambda(m)}{\sqrt m}K_n(t-\log m)
 -\sum_{l\ge1}\int K_n(u)e^{-(2l+1/2)(t-u)}\,du.
$$
This is obtained by convolving the twice differentiated central-entry identity [Suzuki, (1.1) and (1.3)](https://arxiv.org/pdf/2206.03682#page=1) with $K_n$. Its positive pole exponential vanishes by neutrality. Let $\widetilde Z(t)$ be the very same right side with $\Lambda+\Delta\Lambda$ in place of $\Lambda$. This keeps the original elementary archimedean term for comparison. By substituting $y=e^{t-u}$ in the continuous part of $dE$,
$$
 \widetilde Z(t)-Z_X(t)
 =\sum_{w\in\mathcal W}\widehat K_n(w)e^{wt}
 -\int y^{-1/2}K_n(t-\log y)\,dE(y)
$$
for $t>\log Y_0+3$. For $j\le5$, $\|D^j f_n\|_1\le n^j$ by differentiating $j$ distinct uniform factors, each giving a measure of variation $n$. Therefore $\|K_n\|_1+\|K_n'\|_1\ll_{a,b} n^5$. Integration by parts with $E(y)$ on the support $e^{t-3}\le y\le e^{t+3}$ proves
$$
 \boxed{|\widetilde Z(t)-Z_Y(t)|\ll_{a,b,\gamma,Y_0} n^5(1+t)e^{-t/5}.} \tag{2}
$$
The exact completion has changed. Its effect beyond changing the prime coefficients in this local mixed formula is exponentially small for $t\in I_n$. No analogous error is asserted for general test functions.

## 5. Exponential failure on the moving interval

For completeness the following interpolation argument prevents cancellation by any unknown original zeros. Use the fixed target $w_*=\delta+i\gamma$ with $\delta=1/10$. For $|\Im w|\le 4n$ the absolute sum of coefficients $m_w|\widehat K_n(w)|$ is $O(n^5\log n)$ by the uniform transform bounds and the zero count. On the higher bands $|\Im w|\ge4n$ the two main factors each have modulus at most $1.1n/|\Im w|$ for large $n$ by the two exponentials. The dyadic products are bounded uniformly. Summing dyadically, including $e^{\Re w t}\le e^{(n+1)/2}$, gives a tail $O(e^{-n})$ throughout $I_n$.

Set $b_0=\delta/2$, and use all distinct sites other than $w_*$ with $|\Im w|\le4n$ and $\Re w>b_0$. Their number $d$ is $O(n^\alpha\log^5 n)$ with $\alpha=3(1/2-b_0)/(3/2-b_0)<1$, by [the Ingham density exponent and Huxley refinement, equation (2)](https://arxiv.org/pdf/2507.15184#page=1) for the actual zeta sites, plus four for the new sites. Let $h=r_n/n$ and form
$$
 \sum_{j=0}^d A_j u^j
 =\prod_w\frac{u-e^{h w}}{e^{h w_*}-e^{h w}} .
$$
Discreteness gives a fixed positive distance from $w_*$ to every other site. Since $h|w_*-w|=o(1)$ uniformly, the denominators are bounded below by a constant times $h$. Thus $\sum |A_j|\le(C/h)^d=e^{o(n)}$, since $d\log^2 n=o(n)$. Also $d<n$ eventually. Applying these coefficients to $Z_Y(n+jh)$ isolates
$$
 m_{w_*}\widehat K_n(w_*)e^{nw_*}+O(e^{b_0 n+o(n)}).
$$
Here $\widehat K_n(w_*)\to(w_*^2-1/4)^2\ne0$, by the locally uniform Taylor expansion and $p/n^2\to0$. Consequently
$$
 \boxed{\quad\max_{0\le j\le n}|Z_Y(n+jr_n/n)|\ge e^{n/10-o(n)}.\quad}
$$
By (2) the same lower rate holds for $\widetilde Z$. The two diagonal entries grow at most polynomially by the same coefficient estimate at $t=0$, so at some grid point the model determinant is exponentially negative at every sufficiently large $n$. This conclusion concerns a maximum across the short interval. It does not assert failure at a predetermined single phase.

The comparison keeps a common positive theta law for all scales, exact low zeros, integer Euler multiplicities and a sparse perturbation of large primes. A proof for zeta can still exploit the exact relation between the **specified** gamma factor and the **unmodified** prime coefficients. The construction identifies where those extra data matter.
