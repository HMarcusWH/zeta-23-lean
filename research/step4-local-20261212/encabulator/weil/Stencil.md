# The nine-mode stencil

## Result and scope

The eight vanishing moments in the Encabulator's even example select an especially useful direction. At each aperture the only active indices are $0,\pm q,\pm2q,\pm3q,\pm4q$. We obtain three results.

* At $L=49/4$ the verified channel enclosures fit the unmodified directional checker after exact outward rational rounding. Its physical Rayleigh quotient lies strictly between $3.6394811353\cdot10^{-16}$ and $3.6394811418\cdot10^{-16}$. This is one Rayleigh quotient. The smallest eigenvalue is a different quantity.
* For **every real $12<L\le620$** and every positive integer $q$ allowed by $4q\le\lceil L/4\rceil$, the exact Weil form on that direction is positive. The lower bound in the normalization of (2) is $10^{-24}$. This uses published finite zero verification and explicit estimates for all omitted sites.
* For $q=1$ the exact exponential rate of the largest negative part on each growing window is the rightmost centered zero abscissa, times the window's right endpoint. The same holds for any choice of one admissible stride per window. Thus the vanishing moments and the fixed nine active indices retain the full difficulty of RH. Section 6 explains what changes if one increases the number of moments with the aperture.

The finite range, the asymptotic identity, and the software checks are separate conclusions. There is no proof here of an independent subexponential upper bound on the negative part at unbounded apertures.

## 1. Physical convention and an exact reduction

Use the basis $L^{-1/2}e^{2\pi i k x/L}$ on $[0,L]$, extended by zero. Write $H_L$ for the direct canonical Weil matrix, with the pole term minus the corrected Archimedean and prime channels in the [source decomposition](https://github.com/HMarcusWH/zeta-23-lean/blob/f6471f0e2027e2aaaca1315e0768826ee01e5840/Zeta23/CCM/CanonicalSourceChannels.lean). For the smooth-enough real combinations below, use the standard Weil explicit formula in the normalization
$$
 F_f(w)=\int e^{-wx}f(x)\,dx,\qquad
 W(f,f)=\sum_w m_w F_f(w) F_f(-w).
$$
Here $w=\rho-1/2=\delta+i\gamma$ runs over distinct nontrivial zeta zeros in centered coordinates and $m_w$ is the multiplicity. For clarity, if $A(t)=\int f(x+t)f(x)\,dx$, the physical expression is
$$
 2F_f(1/2)F_f(-1/2) - 2\sum_{k\ge2}\frac{\Lambda(k)}{\sqrt{k}}A(\log k)
 - (\log\pi) A(0)
 + \frac1{2\pi}\int_{\mathbb R}|F_f(it)|^2\Re\psi(1/4+it/2)\,dt .
$$
Here $\psi=\Gamma'/\Gamma$. Expanding the digamma integral gives the regularized density $e^{-t/2}/(1-e^{-2t})$ in the subtracted channel. For these compact functions the endpoint vanishing below gives absolute convergence, or one can use smooth compact mollification and pass to the limit by dominated convergence. This is the analytic source identity used throughout. The finite Python replay checks arithmetic under the source identity.

Put $K=\lceil L/4\rceil$, $b_L=L^2/(16\pi^2)$ and $\omega=2\pi q/L$. Select
$$
 y_{qj}=(-1)^j\binom8{4+j},\qquad
 u_{qj}=(b_L+q^2j^2)y_{qj},\qquad -4\le j\le4 .
$$
All other entries vanish. Since $4q\le K$, we have $L>16q-4\ge12q$. In particular $4\omega<2.1$. The order-eight finite difference kills $\sum k^r y_k$ for $0\le r\le7$. The moments of $u$ vanish through degree five. Put $p(x)=(2\sin(\omega x/2))^8$. Its Fourier coefficients are precisely the seed on the active indices. The physical vector is
$$
 f(x)=q^2 L^{-1/2}\omega^{-2}(1/4-\partial_x^2)p(x)
 \quad (0\le x\le L).
$$
Both $p$ and its first seven derivatives vanish at the endpoints. Integrating twice by parts and combining the nine simple fractions gives
$$
 F_f(w)=\frac{q^2}{\sqrt L}\,8!\,\omega^6(1-e^{-wL})
 \frac{1/4-w^2}{w\prod_{j=1}^4(w^2+j^2\omega^2)}. \tag{1}
$$
Indeed the common denominator for $\sum_j y_{qj}/(w-ij\omega)$ has degree nine. The first eight cancellations force a constant numerator, which is $8!\omega^8$ by the eighth moment. Removable singularities are filled by continuity. The two pole values vanish exactly.

Define $C_\omega(w)$ and the rescaled value $P(L,q)$ by
$$
 C_\omega(w)=\frac{-(1/4-w^2)^2}{w^2\prod_{j=1}^4(w^2+j^2\omega^2)^2},\qquad
 P(L,q)=\frac{L\,u^{\mathsf T}H_Lu}{q^4(8!)^2\omega^{12}} .
$$
The minus sign comes from the odd denominator in (1). Paired symmetry gives
$$
 P(L,q)=\sum_w m_w C_\omega(w)(2-e^{wL}-e^{-wL})
 =2\sum_w m_w C_\omega(w)(1-e^{wL}). \tag{2}
$$
At $w=i\gamma$, $C_\omega(i\gamma)\ge |\gamma|^{-14}$ since $|\gamma|>4$ as recalled below. Each such site contributes $4m_w C_\omega(i\gamma)\sin^2(\gamma L/2)$.

There is an exact reduction on the physical side as well. Write $h=L/q$. Then $u_{qj}=q^2(b_h+j^2)y_{qj}$. For a channel with off-diagonal entries $(s_j-s_i)/(i-j)$, the compressed entries have precisely that form with primitive $s_{qj}/q$. The restricted diagonal and the common scalar are unchanged at their **actual aperture $L$**. Dividing the quadratic form by $q^4$ now leaves the nine-index calculation with parameter $b_h$. For instance the reduced prime primitive is
$$
 \frac1{q\pi}\sum_{k\le e^L}\frac{\Lambda(k)}{\sqrt{k}}\sin(2\pi j\log(k)/h).
$$
The prime diagonal still contains the factor $1-\log(k)/L$. Thus the reduction saves indices while retaining all prime-power events through $e^L$. The finite matrix at $h$ cannot supply those data.

## 2. A tail estimate with explicit constants

Use [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) through $T=3\cdot10^{12}$. The usual logarithmic derivative of the Hadamard product for $\xi$ gives
$$
 \sum_w m_w\Re\frac1{s-\rho}
 =\frac1s+\frac1{s-1}-\frac12\log\pi
   +\frac12\psi(s/2)+\frac{\zeta'}{\zeta}(s),\qquad s>1 .
$$
Indeed the constant in the real logarithmic derivative vanishes by reflection about $1/2$. Evaluating at the regular limit $s=1$ and using symmetry gives $\sum m_w\Re(1/(\rho(1-\rho)))=2+\gamma_E-\log(4\pi)<0.05$. All terms are positive. A site with $|\gamma|\le4$ would lie on the line and contribute at least $1/(16+1/4)>0.05$, impossible.

At $s=T+1$ the right side is below 17 by $\psi(x)<\log x$, $\zeta'/\zeta(s)<0$ and $\log(T+1)<29$. The digamma inequality also follows by Jensen applied to the logarithm of a gamma random variable. For $|\gamma|>T$,
$$
 \Re\frac1{s-\rho}=\frac{s-\Re\rho}{(s-\Re\rho)^2+\gamma^2}
 \ge\frac{T}{3|w|^2},\qquad
 \sum_{|\gamma|>T}\frac{m_w}{|w|^2}<\frac{51}{T}. \tag{3}
$$
These bounds include both signs. The product in (2) gives $|C_\omega(w)|\le4|w|^{-14}$ on this tail by $4\omega<2.1$. Its entire possible cost is at most
$$
 16 e^{L/2}\cdot 51\,T^{-13}. \tag{4}
$$
We used $|2-e^{wL}-e^{-wL}|\le4e^{L/2}$. The power $T^{-13}$ uses the high-site mass in (3), which is substantially smaller than the total zero mass.

## 3. Uniform finite positivity

The included checker brackets one line zero in each interval $[x,x+1]10^{-8}$ with
$$
 A=1413472514,\qquad B=2102203963,\qquad D=2501085758
$$
as the three choices of $x$. Call their ordinates $\gamma_1,\gamma_2,\gamma_3$. Assume $12<L\le620$. At least one of the three distances $\|\gamma_i L/(2\pi)\|_{\mathbb R/\mathbb Z}$ exceeds $1/400$.

To prove this claim, take $k$ nearest to $\gamma_1L/(2\pi)$, so $1\le k\le1650$. If all distances were at most $1/400$, each other nearest integer $\ell$ would satisfy
$$
 |k\gamma_i-\ell\gamma_1|\le(\gamma_i+\gamma_1)/400 .
$$
For $X=B,D$ respectively the lower bound for $10^8|k\gamma_i-\ell\gamma_1|$ is $|kX-\ell A|-k-\ell$. This is minimized by taking $\ell$ nearest to $kX/A$, since moving to the other adjacent integer changes the absolute integer discrepancy by at least two when nonzero here. More explicitly, $A$ is even, so the two adjacent discrepancies differ by an even number. In case of a tie choose the larger neighbor. Beyond the adjacent pair the bound increases. The checker takes the minimum over $k$ of the larger of the two lower bounds and gets $12740988$, attained at $k=39$. This exceeds $(A+D+2)/400$.

For the separated ordinate, $|\sin(\gamma_i L/2)|>2/400$ by concavity on the first quadrant. Just that one site contributes more than $16/(400^2\,26^{14})$. The other verified sites contribute nonnegatively. Subtracting (4) gives
$$
 P(L,q)>\frac{16}{400^2\,26^{14}}
 -\frac{16\cdot51\,(2719/1000)^{310}}{(3\cdot10^{12})^{13}}
 >10^{-24}. \tag{5}
$$
The bounds here hold for the whole continuum and all admissible strides. The input height $T$ remains unchanged.

## 4. What the same nine entries detect at infinity

Let $\Delta=\sup_w\Re w\in[0,1/2]$. Fix real $12<a<b$. For every sufficiently large integer $n$ choose one positive integer $q_n$ with $4q_n\le\lceil na/4\rceil$. Use that same stride throughout $a\le h\le b$ and put $L=nh$. This includes the constant choice $q_n=1$. Then
$$
 \boxed{\lim_{n\to\infty}\frac1n\log\left(1+\max_{a\le h\le b}[-P(nh,q_n)]_+\right)=b\Delta.} \tag{6}
$$
The same result holds for the positive part. If $\Delta>0$, both signs occur on **every sufficiently late window**. The exponent is unchanged if one uses the physical quadratic form or its Rayleigh quotient. All rescaling factors and their reciprocals grow at most polynomially. For a discrete version one may restrict $h$ to the grid $2^{-\lceil cn\rceil}\mathbb Z$ for any fixed $c>0$.

**Proof.** Write $P_n(h)=P(nh,q_n)$ and $C_n(h,w)=C_{2\pi q_n/(nh)}(w)$. For complex $h$ with $\Re h\ge a$ we have $|8\pi q_n/(nh)|\le2.1$. Since $|w|>4$, the functions $C_n$ are analytic there and
$$
 |C_n(h,w)|\asymp |w|^{-14},\qquad
 |\partial_h C_n(h,w)|\ll_a |w|^{-14}
$$
uniformly. This follows by bounding each $|1+j^2\omega^2/w^2|$ between $1-(2.1/4)^2$ and $1+(2.1/4)^2$ and differentiating. On the real interval (2) and (3) give $|P_n|\ll e^{nb\Delta}$ and $|P'_n|\ll n e^{nb\Delta}$. This proves the upper bounds and settles $\Delta=0$.

Suppose $\Delta>0$. Choose $h_0\in(a,b)$ and $d=\min(h_0-a,b-h_0)$. Take $v>0$ so small that $v<d$ and $b/2-d^2/(2v)<-1$. Use the positive Gaussian density
$$
 \phi_n(h)=\sqrt{n/(2\pi v)}\,e^{-n(h-h_0)^2/(2v)}
$$
on the real interval, of total mass at most one. For a real modulation $\tau$ define
$$
 I_n(\tau)=\int_a^b P_n(h)e^{-i\tau nh}\phi_n(h)\,dh,
 \qquad D_\tau(w)=h_0\delta+\tfrac v2\big(\delta^2-(\gamma-\tau)^2\big).
$$
The constant part of (2) contributes $O(1)$. For the exponential at a site $w$, complete the square with $z=w-i\tau$ and move its individual integral to the horizontal segment at imaginary height $v\Im z$. The real part of its saddle $h_0+vz$ is at least $d/2$ from both endpoints. On a vertical edge at signed height $t$ between $0$ and $v\Im z$ the real exponent divided by $n$ is at most
$$
 b/2-d^2/(2v)+t^2/(2v)-t\Im z\le -1 .
$$
Thus the two edges cost $O_v(\sqrt n e^{-n}|w|^{-14}|\gamma-\tau|)$, summable with multiplicities. On the horizontal segment the bound is $O(|w|^{-14}e^{nD_\tau(w)})$ by the real Gaussian integral. For each fixed site the horizontal integral equals
$$
 e^{n(h_0z+vz^2/2)}\left(C_n(h_0+vz,w)+O_w(n^{-1/2})\right)
$$
by the derivative bound and the truncated Gaussian first absolute moment. Only the individual rational amplitudes are moved off the real interval. No holomorphic continuation of the full zero sum in $h$ is needed.

At $\tau=0$ every score satisfies $D_0(w)\le h_0\Delta-7v$ since $|\gamma|>4$. Choose a site $w_*$ with positive $\delta_*$ so close to $\Delta$ that $h_0\delta_*>\max(0,h_0\Delta-7v)$. At $\tau=\gamma_*$ its score is strictly larger than $h_0\delta_*$. A nearby $\tau$ preserves this strict bound and avoids all ties between distinct sites. For differing ordinates a tie rules out only one real $\tau$, and for equal ordinates the score is strictly increasing in $\delta$. There is a unique maximum $D$ separated by a positive gap because the scores tend to $-\infty$ at high ordinates. Its leading amplitude is uniformly bounded away from zero, even when $q_n/n$ varies. Consequently $|I_n(\tau)|\gg e^{nD}$ and $|I_n(0)|=o(e^{nD})$.

Since $P_n$ is real, the integral of each of its two parts against $\phi_n$ is at least $(|I_n(\tau)|-|I_n(0)|)/2$. Each maximum is therefore at least a constant times $e^{nD}$. Let $h_0$ tend to $b$ and $\delta_*$ to $\Delta$. This proves (6). For the discrete claim choose $D>b\Delta-c\log2$ as close as desired to $b\Delta$. The derivative bound loses at most $O(n e^{nb\Delta}2^{-\lceil cn\rceil})$ in passing to a grid point in the interval, which is $o(e^{nD})$. This completes the proof.

In particular, subexponential growth of the maximum negative part even along an unbounded subsequence of these windows would imply RH. Checking a single point in each window has weaker quantifiers. Neither the finite source certificate nor the reduction of Section 1 supplies the required window estimate.

## 5. Replaying the arithmetic

From this directory run `python3 -IB verify_stencil.py` for the analytic constants. To test the actual source and direction checkers as well, run `python3 -IB verify_stencil.py --repo /path/to/Riemann-Encabulator-2` at [revision e4eb516](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/discovery/analysis). The output includes the brackets and channel checks.

The source operation verifies the fixed aperture $49/4$. For each of its 19 intervals the script uses continued fractions to enclose the endpoints by short rationals. It checks containment by exact rational ordering and enforces the 48-bit numerator and denominator limits. It then uses the actual `weil.propose` and `weil.verify` with zero shift, and verifies the Rayleigh bounds by exact division. The directional checker retains its conditional status. Its named inputs here are supplied by the separate source check under the documented analytic derivation. The tests at strides $1,2,3,7,23,37,100$ check just the exact weight-polynomial identities through the arithmetic routines. The public direction profile itself has a cutoff of 12. No source was generated at any other aperture.

For the three low ordinates, the script evaluates $\zeta(s)$ at the two endpoints of each interval with $s=1/2+it$, $N=400$, and the Euler–Maclaurin sum
$$
 \sum_{j<N}j^{-s}+N^{-s}\left(\frac N{s-1}+\frac12+
 \sum_{r=1}^{20}\frac{B_{2r}(s)_{2r-1}}{(2r)!N^{2r-1}}\right).
$$
The rising factorial satisfies $|(s)_{40}|\le49^{40}$ for $10<t<26$. The periodic Bernoulli bound gives remainder at most $|B_{40}|49^{40}\sqrt N/(40!N^{40}\cdot39.5)<10^{-61}$. The rational terminal multiplier is smaller than 44 in modulus. The grid unit is $10^{-68}$. Correctly rounded decimal logarithms at precision 95 and integer square roots give inputs within one unit. Machin alternating sums bound the rounded period within one unit. The accumulated angle error is below $10^3$ units, since $t<26$ and $\log N<6$. Each of the 95 Taylor steps has propagated rounding error bounded by $e^4$ units per coefficient via the factorial recurrence. The degree-95 remainder is at most $4^{96}/96!<10^{-85}$. Even summing the errors of 400 terms, the terminal multiplier, and the analytic remainder leaves each component error below $10^{-53}$.

The endpoint dot products are strictly negative after allowing these errors. The functional equation makes $e^{i\theta(t)}\zeta(1/2+it)$ real and continuous, with $2\theta'=\Re\psi(1/4+it/2)-\log\pi$. The series $\psi(z)=-\gamma_E+\sum_{k\ge0}(z-1)/((k+1)(k+z))$ gives $|\theta'|<100$ here, using $|z-1|<14$ and $\sum_{k\ge0}((k+1)(k+1/4))^{-1}\le5$. Hence the phase change on a bracket is less than $10^{-6}$. The negative dot product forces opposite real signs and a zero in each disjoint bracket. The code checks the displayed numerical inequalities. The explicit formula, the contour argument and the published finite verification are mathematical inputs outside this arithmetic replay.

## 6. Why increasing the order can hide the obstruction

One can prove positivity at unbounded lengths for a related choice. Take $L\ge16$, $M=\lceil L/4\rceil$, stride one, and use $(-1)^j\binom{2M}{M+j}$ on $|j|\le M$ as the seed. Repeat (1) with $8!\omega^6$ replaced by $(2M)!\omega^{2M-2}$ and product up to $M$. The corresponding $P_M$ uses that same replacement in the normalization. Now $M\omega<2$. The first bracketed site alone contributes at least $4\cdot15^{2-4M}\sin^2(\gamma_1L/2)$. For $|\gamma|>T$ use $|w^2+j^2\omega^2|\ge|w|^2/2$ to bound the absolute tail by
$$
 816\cdot4^M T^{3-4M}e^{L/2}.
$$
If $|\sin(\gamma_1 L/2)|\ge e^{-L}$, the ratio of this cost to the single-site lower bound is at most
$$
 T^3\left(\sqrt2\,e^{5/2}\cdot15/T\right)^L<1/2
$$
by $M\ge L/4$. Thus $P_M>0$ at every such length. For any $L\ge16$, at least one of $L,L+1$ satisfies this condition, since $|\sin(\gamma_1/2)|>1/2$ while $e^{-L}+e^{-L-1}<1/2$. In each interval $[j,j+1]$ the exceptional lengths have measure $O(e^{-j})$ by the linear lower bound for sine in terms of distance to $\pi\mathbb Z$.

This last argument allows arbitrarily large apertures. Its order increases with $L$ and damps unknown sites exponentially. For the nine-index stencil the order stays at eight, and (6) shows exactly which upper bound is still needed.
