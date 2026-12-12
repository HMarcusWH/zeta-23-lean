# A fixed-center comparison that separates tied zeros

**Status.** The one remaining step on this route is to prove that a particular sequence of squared magnitudes does not eventually increase strictly. The comparison below is proved for a long initial interval and a two-parameter region of unbounded extent. The region has a finite bound on the ratio of the two indices. This leaves the independent proof open.

## 1. The test

Write $H=\xi'/\xi$ for the logarithmic derivative with respect to the argument of the entire completed zeta function. Use the same real expansion center for all orders. Define
$$
 h_j=[z^j]H\left(\frac32+\frac{2z}{1-z}\right),\qquad
 Q(X)=\frac{(1-X)(1+iX)}4,\qquad
 D(n,m)=\sum_{k=0}^{2m}[X^k]Q(X)^m\,h_{n+k},\qquad
 D_m=D(m^2,m).
$$
Here $n,m\ge1$. The last expression needs $2m+1$ consecutive real coefficients. The coefficient absolute sum of $Q$ is $(2+\sqrt2)/4<1$. The real and imaginary parts of $D$ can be computed without complex transcendental arguments. See the [direct and reflected enclosures](../xi/Xi.md).

The following are paper deductions.
$$
 \boxed{\quad\mathrm{RH}\quad\Longleftrightarrow\quad
 |D_{m+1}|^2\le |D_m|^2\text{ for arbitrarily large integers }m.\quad}        \tag{1}
$$
Under RH the magnitude ratio tends to a number in $(0.052,0.054)$. Under failure it tends to infinity, and the criterion remains sufficient if the inequality is weakened to $|D_m|\le\exp(o(m^2))$ on an unbounded subsequence. Independently of the answer, write $M=225\,000\,000\,000\,000\,000\,000\,000\,000=25(3\cdot10^{12})^2$. The numerical enclosures and the published finite-height theorem give
$$
 |D_{m+1}|<|D_m|/4\qquad (1\le m<M).                                      \tag{2}
$$
The integer here indexes this coefficient test. It is not a log length or a new verification height for zeta. No enumeration to $M$ occurs. The arguments establishing the finite range and the implication (1) are separate.

## 2. Why cancellation cannot hide a defect forever

Let $p=\rho-1/2=d+i\gamma$ range over nontrivial zeta zeros with multiplicity. Put
$$
 \lambda_p=\frac{p+1}{p-1},\qquad w_p=\frac{2}{1-p^2}.
$$
The [logarithmic derivative expansion](../tilt/Descent.md) at shift zero yields
$$
 h_j=\sum_p w_p\lambda_p^j\quad(j\ge1),\qquad
 2h_0=\sum_p w_p,\qquad
 D(n,m)=\sum_p w_p\lambda_p^n Q(\lambda_p)^m .                               \tag{3}
$$
For the constant coefficient, pairing $p,-p$ in the centered genus-one product cancels the regularizing terms. The series in (3) converge absolutely for fixed indices. The elementary first zero sum gives $|\gamma|>4$ and $\sum_p\gamma^{-2}<0.11$ as in [Sphere §2](https://github.com/HMarcusWH/zeta-23-lean/blob/6a447779cdcfbeb2d7513f2f4e2993065aeb4244/research/step4-local-20261212/local/proofs/Sphere.md). In particular $\sum_p|w_p|<0.22$. Direct calculation gives
$$
 |Q(\lambda_p)|^2=\frac{d^2+(\gamma+1)^2}{2((1-d)^2+\gamma^2)^2},\qquad
 |Q(\lambda_p)|<1/|\gamma|,\qquad
 \log|\lambda_p|\le 1/\gamma^2.                                            \tag{4}
$$
For the last inequality use $\tfrac12\log(1+4d/((1-d)^2+\gamma^2))$ for $d>0$, and the nonpositive sign otherwise. For the middle one use $d^2+(\gamma+1)^2<2\gamma^2$.

Assume RH fails. Then $R=\max_p|\lambda_p|>1$ by reflection. Its maximizers form a nonempty finite set with a gap to all other moduli, since the moduli tend to one at large heights. At fixed radius $R$, put $\lambda_p=R e^{i\theta}$. All these arguments have $|\theta|<\pi/2$, since $\Re\lambda_p=(|p|^2-1)/|p-1|^2>0$. Conjugate sites occur together. In
$$
 16 |Q(\lambda_p)|^2=(1+R^2-2R\cos\theta)(1+R^2-2R\sin\theta)
$$
the negative angle wins over its positive conjugate, and both factors increase strictly with $|\theta|$ on the negative side. Thus the largest $|Q|$ among these sites belongs to one distinct site $p_*$ by injectivity of the Möbius map. Multiplicity contributes a positive integer $b_*$.

Writing $q_*=|Q(\lambda_{p_*})|>0$, the expansion gives, for some $c>0$ depending on the divisor,
$$
 D_m=b_*w_{p_*}\lambda_{p_*}^{m^2}Q(\lambda_{p_*})^m(1+O(e^{-cm})).
$$
The other maximizers lose a fixed factor raised to $m$. Every smaller modulus loses a fixed factor raised to $m^2$, even after the cost $q_*^{-m}$. Absolute summability handles their full sum. Therefore
$$
 \frac{|D_{m+1}|}{|D_m|}=R^{2m+1}q_*(1+o(1)),\qquad
 \lim_m\frac{\log(1+|D_m|)}{m^2}=\log R>0 .                                 \tag{5}
$$
This only uses a maximum in the disk coordinate. No rightmost zero in the original coordinates is required.

Under RH all moduli are one. There is a largest $|Q|$ by (4), again unique among distinct sites by the same angle argument, and the remaining ratios have a strict gap since $|Q|\to0$. Formula (5) holds with $R=1$ and zero logarithmic rate. In particular there is eventual decrease. This proves (1) without a numerical verification height. The independent [signed Weil criterion](https://github.com/HMarcusWH/zeta-23-lean/blob/6a447779cdcfbeb2d7513f2f4e2993065aeb4244/research/step4-local-20261212/dual/Scalar.md) follows from cofinal success in (1), since on RH every such energy is nonnegative.

## 3. Isolating one line pair with fifteen positive-order coefficients

For the estimates in this section and §4 use [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) with $T=3\cdot10^{12}$. Every zero of height at most $T$ is on the line. Multiplicities are allowed. Set $h_{-j}=h_j$ for $j>0$, and use $2h_0$ in place of $h_0$ only in the following central difference. For $r\ge1$ it gives
$$
 B_r=50^r\sum_{j=1-r}^{r-1}(-1)^j\binom{2r-2}{r-1+j}h_j
     =\tfrac12\sum_p\left(\frac{200}{1-p^2}\right)^r .
$$
Indeed $2-\lambda_p-\lambda_p^{-1}=4/(1-p^2)$ and reflection gives the negative indices. The sum $S_r$ over the positive ordinates through $T$ of $x_\gamma^r$, $x_\gamma=200/(1+\gamma^2)$, differs from $B_r$ by at most $11(200/T^2)^{r-1}$. This follows from $|1-p^2|\ge\gamma^2$ and the reciprocal square sum. Every summand of $S_r$ is positive.

The [rational calculation](test.py) bounds $S_{16}<0.93885$ and $S_{16}/S_{15}>0.99605$. Thus the largest $x_\gamma$ is greater than $0.99605$ by the weighted mean and smaller than $0.99607$ by its sixteenth power. Since $0.99605^{16}+0.59^{16}>0.93885$, every other positive site, with repetitions included, has $x_\gamma<0.59$. There is one first pair with $14<\gamma_1<14.2$. All other ordinates have absolute value above 18.

On the line $|Q|^2=(1+2\gamma/(1+\gamma^2))/(2(1+\gamma^2))$. For the positive member of the first pair write $q=|Q(\lambda_{i\gamma_1})|$ and $b=w_{i\gamma_1}$. The above intervals give
$$
 0.052<q<0.054,\quad b>0.0099,\quad
 |Q(\lambda_{-i\gamma_1})|<0.88q,\qquad
 |Q(\lambda_{i\gamma})|<0.8q\quad (18<|\gamma|\le T).
$$
The total weight of the verified sites is below $0.093$ since $2h_0<0.093$ by the table and every other term in (3) has positive real part for the constant sum. This also proves the claimed limiting interval under RH.

## 4. A region with no upper bound on the two individual indices

For $m\ge14$ and $1\le n\le M m$, the first positive site gives
$$
 \left|\frac{D(n,m)}{b\lambda_{i\gamma_1}^n Q(\lambda_{i\gamma_1})^m}-1\right|
 \le 0.88^m+10(0.8)^m+23(1/2)^m<0.62.                                    \tag{6}
$$
The first two terms follow from §3. For the third, at $|\gamma|>T$ use (4) and $e^{25}/T<0.052/2$. This charges all unverified sites, even if they are off the line. The error bound is independent of $n$ inside the stated region. Thus for **any** $n,n'$ in the corresponding two bands,
$$
 \frac{|D(n',m+1)|}{|D(n,m)|}
 \le 0.054\,\frac{1+0.62}{1-0.62}<1/4 .
$$
The relevant bands here are $1\le n\le Mm$ and $1\le n'\le M(m+1)$. The [Encabulator run](results.txt) optimizes the ratio over the allowed independent errors. For $n=m^2$ and $n'=(m+1)^2$ both bands hold through $m=M-1$. The direct computation of the first 14 transitions using the first 255 positive-order coefficients gives a worst magnitude ratio below $0.13$. Together these prove (2).

The required diagonal has $n/m=m$. No fixed finite enlargement of $M$ proves (1) on an unbounded subsequence.

## 5. A control with tied growing sites

Multiply the actual centered completion $X(w)=\xi(1/2+w)$ by two real even quartic polynomials with roots $\pm d\pm i\gamma$.
$$
 (d_1,\gamma_1')=(1/5,30),\qquad
 (d_2,\gamma_2')=(2/5,\sqrt{45023/25}).
$$
The centered reflection symmetry is preserved. The Euler product is changed. These are control inputs only, and the height theorem is applied solely to the original divisor. The extra contributions in (3) are exact logarithmic derivatives of the two polynomials.

All four right sites have the same modulus since $(1+d^2+\gamma^2)/d=22526/5$. Their log modulus $\ell$ is $\operatorname{atanh}(10/22526)$, between $0.000443$ and $0.000445$. At $p=1/5+30i$ the winner has $0.024<q_*<0.025$ and $|w_p|>0.002$. All other right sites have $|Q|<0.96q_*$. The four left sites have $|\lambda|<1$ and $|Q|<0.025$ by (4) and reflection of $d$. For $4000\le m\le4501$ the true unmodified sum is bounded by $0.093(0.054)^m+0.22(0.026)^m$ by the estimates in §4. Since $0.96q_*e^{4000\ell}>0.054$, every nonwinning contribution is suppressed. The sum of the eight new absolute weights is below $0.018$. Relative to the new winner the total error is bounded by $200(0.96)^m<0.001$.

The planted ratio is therefore between $q_*e^{(2m+1)\ell}$ times $999/1001$ and the same expression times $1001/999$. The exact calculation gives a ratio **below 0.9 at 4000** and **above 1.25 at 4500**. This demonstrates delayed growth with equal radii. It supplies no assertion about off-line zeros of the actual function.

## 6. Reproduction and limits

From this directory run `python3 -IB test.py /absolute/path/to/Encabulator /fresh/output/path` with the [PR 20 checkout](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884). The tilted coefficients also give 42 decreases and 21 increases in 63 comparisons, and all 64 satisfy $|h_n(t_n)|<0.997\cdot2\Re h_0(t_n)$. Absolute squares of interval rectangles are bounded by summing the two coordinate bounds. The underlying integer enclosures enter before rounding. For the simplex checks round the upper ratios of squared magnitudes upward to multiples of $10^{-30}$. The largest cost over probability weights is the largest individual cost. The original 64-column request exceeded the engine dimension limit. The replay uses groups of at most 16 with unchanged verifier limits.

Three further LPs bound $q(1+y)/(1-x)$ over $0\le x,y\le r<1$ by setting $t=1/(1-x)$, $u=tx$, $v=ty$ and adding two nonnegative slacks. The inputs are $(q,r)=(0.054,0.62),(0.89,0.001),(0.79,0.001)$, the last applying to the reciprocal of the planted growth. There are 13 LPs in this study. Each proof is checked in Node and in Python with and without optimization, including a deliberate goal change. These certificates cover the finite rational optimization. The analytic source, the spectral expansion and the unbounded quantifiers are distinct parts of the argument.
